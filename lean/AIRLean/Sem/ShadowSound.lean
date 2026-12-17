import AIRLean.Sem.MonitorSound

/-!
# Soundness of vector, aggregate and fast-path shadows

Extends `Sem.MonitorSound` from scalar shadows (`Sh`) to vector and aggregate shadow trees
(`Shd`) and the monitor's fast path (`Monitor.fastLvl`, `Monitor.mfast`):

* **Exact-bits predicate (`Shd.allBitsExact`)**: every scalar leaf of a shadow tree has exact
  bits (`Sh.bitsExact`). Clean shadows have exact bits (`shd_clean_bitsExact`), summaries reflect
  leaf exactness (`shd_summary_bitsExact`), raising and approximating destroy exact bits on every
  leaf (`shd_map_not_bitsExact`, `shd_raise_not_bitsExact`, `shd_approx_not_bitsExact`), and
  element-wise joins, `markNew`, `opSh` and `freezeSh` preserve exact bits only from exact inputs
  (`shd_join_bitsExact`, `markNew_bitsExact`, `opSh_bitsExact`, `freezeSh_bitsExact`).
* **Lane-wise relational agreement (`ShdAgree`)**: matches `MonitorSound.bagree` on `.one` and
  holds element-wise on `.many` over `.vec`/`.agg` values. `selectSh_agree` (both scalar and
  vector `select`), `extractElementSh_agree`, `insertElementSh_agree`, `shuffleSh_agree`,
  `extractValueSh_agree` and `insertValueSh_agree` prove that each shadow transfer function agrees
  with the corresponding `Sem.Eval` operation.
* **Fast path (`opndCode_lt4`, `fastLvl_spec`)**: whenever `Monitor.fastLvl` fires (`< 4`), the
  path is untainted, every operand has a scalar shadow with `bad = none`, and decoding the code
  equals the exact `Lvl.join` of the operands' levels.
-/

namespace AIRLean.Sem.Shadow

/-- Every scalar leaf of a shadow tree has exact bits (`Sh.bitsExact`). -/
def Shd.allBitsExact : Shd → Bool
  | .one x => x.bitsExact
  | .many xs => xs.attach.all fun ⟨x, _⟩ => x.allBitsExact

/-- Every scalar leaf of a shadow tree has `bitsExact = false`. -/
def Shd.allInexact : Shd → Prop
  | .one x => x.bitsExact = false
  | .many xs => ∀ (i : Nat) (_ : i < xs.size), xs[i].allInexact

/-- Every scalar leaf of a shadow tree has `bad = none`. -/
def Shd.noBad : Shd → Bool
  | .one x => x.bad.isNone
  | .many xs => xs.attach.all fun ⟨x, _⟩ => x.noBad

/-- The shadow tree contains at least one scalar leaf. -/
def Shd.nonEmpty : Shd → Bool
  | .one _ => true
  | .many xs => xs.attach.any fun ⟨x, _⟩ => x.nonEmpty

@[simp] theorem Shd.allBitsExact_one (x : Sh) : (Shd.one x).allBitsExact = x.bitsExact := by
  unfold Shd.allBitsExact; rfl
@[simp] theorem Shd.allBitsExact_many (xs : Array Shd) :
    (Shd.many xs).allBitsExact = xs.attach.all fun ⟨x, _⟩ => x.allBitsExact := by
  conv => lhs; unfold Shd.allBitsExact
@[simp] theorem Shd.allInexact_one (x : Sh) : (Shd.one x).allInexact ↔ x.bitsExact = false := by
  unfold Shd.allInexact; exact Iff.rfl
@[simp] theorem Shd.noBad_one (x : Sh) : (Shd.one x).noBad = x.bad.isNone := by
  unfold Shd.noBad; rfl
@[simp] theorem Shd.noBad_many (xs : Array Shd) :
    (Shd.many xs).noBad = xs.attach.all fun ⟨x, _⟩ => x.noBad := by
  conv => lhs; unfold Shd.noBad
@[simp] theorem Shd.nonEmpty_one (x : Sh) : (Shd.one x).nonEmpty = true := by
  unfold Shd.nonEmpty; rfl
@[simp] theorem Shd.nonEmpty_many (xs : Array Shd) :
    (Shd.many xs).nonEmpty = xs.attach.any fun ⟨x, _⟩ => x.nonEmpty := by
  conv => lhs; unfold Shd.nonEmpty

end AIRLean.Sem.Shadow

namespace AIRLean.Sem

/-- Every vector and aggregate inside `v` is non-empty (true for every non-zero-sized LLVM value). -/
def Val.allNonEmpty : Val → Prop
  | .vec vs => 0 < vs.size ∧ ∀ (i : Nat) (hi : i < vs.size), vs[i].allNonEmpty
  | .agg vs => 0 < vs.size ∧ ∀ (i : Nat) (hi : i < vs.size), vs[i].allNonEmpty
  | _ => True

end AIRLean.Sem

namespace AIRLean.Sem.ShadowSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.MonitorSound

private theorem getElem_set!_self {α : Type} (a : Array α) (i : Nat) (v : α)
    (h : i < (a.set! i v).size) : (a.set! i v)[i] = v := by
  simp [Array.set!_eq_setIfInBounds]

private theorem getElem_set!_ne {α : Type} (a : Array α) (i j : Nat) (v : α)
    (h : j < (a.set! i v).size) (hne : i ≠ j) :
    (a.set! i v)[j] = a[j]'(by simpa using h) := by
  have h1 : (a.set! i v)[j] = (a.setIfInBounds i v)[j]'(by simpa using h) := by
    simp only [Array.set!_eq_setIfInBounds]
  rw [h1]
  unfold Array.setIfInBounds
  split <;> simp [Array.getElem_set, hne]

private theorem array_all_attach_iff {α : Type} (xs : Array α) (p : α → Bool) :
    (xs.attach.all fun ⟨x, _⟩ => p x) = true ↔ ∀ (i : Nat) (hi : i < xs.size), p xs[i] = true := by
  rw [Array.all_eq_true]
  constructor
  · intro h i hi
    have h' := h i (by simp [hi])
    simpa [Array.getElem_attach] using h'
  · intro h i hi
    have h' := h i (by simpa using hi)
    simpa [Array.getElem_attach] using h'

private theorem array_any_attach_iff {α : Type} (xs : Array α) (p : α → Bool) :
    (xs.attach.any fun ⟨x, _⟩ => p x) = true ↔ ∃ (i : Nat) (hi : i < xs.size), p xs[i] = true := by
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hp⟩; exact ⟨i, by simpa using hi, by simpa [Array.getElem_attach] using hp⟩
  · rintro ⟨i, hi, hp⟩; exact ⟨i, by simp [hi], by simpa [Array.getElem_attach] using hp⟩

/-! ## Predicates on shadow trees and values -/

/-- Two values have the same aggregate/vector tree structure (same LLVM type shape). -/
inductive SameShape : Val → Val → Prop where
  | vec {vs ws : Array Val} (hsz : vs.size = ws.size)
      (hl : ∀ (i : Nat) (hi : i < vs.size), SameShape vs[i] (ws[i]'(hsz ▸ hi))) :
      SameShape (.vec vs) (.vec ws)
  | agg {vs ws : Array Val} (hsz : vs.size = ws.size)
      (hl : ∀ (i : Nat) (hi : i < vs.size), SameShape vs[i] (ws[i]'(hsz ▸ hi))) :
      SameShape (.agg vs) (.agg ws)
  | scalar {v w : Val} (hv : isScalarVal v = true) (hw : isScalarVal w = true) :
      SameShape v w

theorem SameShape.refl : ∀ v : Val, SameShape v v
  | .vec vs => .vec rfl fun i hi =>
      have : sizeOf vs[i] < sizeOf (Val.vec vs) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
        simp only [Val.vec.sizeOf_spec]; omega
      SameShape.refl vs[i]
  | .agg vs => .agg rfl fun i hi =>
      have : sizeOf vs[i] < sizeOf (Val.agg vs) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
        simp only [Val.agg.sizeOf_spec]; omega
      SameShape.refl vs[i]
  | .int .. => .scalar rfl rfl
  | .wide .. => .scalar rfl rfl
  | .flt .. => .scalar rfl rfl
  | .ptr .. => .scalar rfl rfl
  | .poison .. => .scalar rfl rfl
  | .undef .. => .scalar rfl rfl

theorem SameShape.symm : ∀ {v w : Val}, SameShape v w → SameShape w v
  | _, _, .vec hsz hl => .vec hsz.symm fun i hi => (hl i (by omega)).symm
  | _, _, .agg hsz hl => .agg hsz.symm fun i hi => (hl i (by omega)).symm
  | _, _, .scalar hv hw => .scalar hw hv

theorem SameShape.trans : ∀ {u v w : Val}, SameShape u v → SameShape v w → SameShape u w
  | _, _, _, .vec h1 l1, .vec h2 l2 => .vec (h1.trans h2) fun i hi => (l1 i hi).trans (l2 i (by omega))
  | _, _, _, .agg h1 l1, .agg h2 l2 => .agg (h1.trans h2) fun i hi => (l1 i hi).trans (l2 i (by omega))
  | _, _, _, .scalar hu _, .scalar _ hw => .scalar hu hw
  | _, _, _, .vec _ _, .scalar h _ | _, _, _, .agg _ _, .scalar h _
  | _, _, _, .scalar _ h, .vec _ _ | _, _, _, .scalar _ h, .agg _ _ => by simp [isScalarVal] at h

/-- Shadow tree `s` matches the vector/aggregate shape of value `v` (every `.many` node has the
same arity as the corresponding `.vec` or `.agg`). -/
inductive ShdShape : Shd → Val → Prop where
  | one (x : Sh) (v : Val) : ShdShape (.one x) v
  | vec {xs : Array Shd} {vs : Array Val} (hsz : xs.size = vs.size)
      (hl : ∀ (i : Nat) (hi : i < xs.size), ShdShape xs[i] (vs[i]'(hsz ▸ hi))) :
      ShdShape (.many xs) (.vec vs)
  | agg {xs : Array Shd} {vs : Array Val} (hsz : xs.size = vs.size)
      (hl : ∀ (i : Nat) (hi : i < xs.size), ShdShape xs[i] (vs[i]'(hsz ▸ hi))) :
      ShdShape (.many xs) (.agg vs)

theorem shdShape_of_sameShape : ∀ {s : Shd} {v w : Val},
    ShdShape s v → SameShape v w → ShdShape s w
  | _, _, _, .one x _, _ => .one x _
  | _, _, _, .vec hsz hl, .vec hvw hss =>
      .vec (hsz.trans hvw) fun i hi => shdShape_of_sameShape (hl i hi) (hss i (by omega))
  | _, _, _, .agg hsz hl, .agg hvw hss =>
      .agg (hsz.trans hvw) fun i hi => shdShape_of_sameShape (hl i hi) (hss i (by omega))
  | _, _, _, .vec _ _, .scalar h _ | _, _, _, .agg _ _, .scalar h _ => by simp [isScalarVal] at h

theorem shdShape_nonEmpty : ∀ {s : Shd} {v : Val}, ShdShape s v → v.allNonEmpty → s.nonEmpty = true
  | _, _, .one _ _, _ => by simp
  | _, _, .vec hsz hl, hv => by
    simp only [Val.allNonEmpty] at hv
    obtain ⟨hpos, hvl⟩ := hv
    rw [Shd.nonEmpty_many, array_any_attach_iff]
    exact ⟨0, by omega, shdShape_nonEmpty (hl 0 (by omega)) (hvl 0 hpos)⟩
  | _, _, .agg hsz hl, hv => by
    simp only [Val.allNonEmpty] at hv
    obtain ⟨hpos, hvl⟩ := hv
    rw [Shd.nonEmpty_many, array_any_attach_iff]
    exact ⟨0, by omega, shdShape_nonEmpty (hl 0 (by omega)) (hvl 0 hpos)⟩

/-- Relational lane-wise agreement: on `.one x` this is `MonitorSound.bagree x`; on `.many xs`
both values are `.vec` (or both `.agg`) of length `xs.size` agreeing at every lane. -/
inductive ShdAgree : Shd → Val → Val → Prop where
  | one {x : Sh} {v w : Val} (h : bagree x v w) : ShdAgree (.one x) v w
  | vec {xs : Array Shd} {vs ws : Array Val} (hsz : xs.size = vs.size) (hvw : vs.size = ws.size)
      (hl : ∀ (i : Nat) (hi : i < xs.size),
        ShdAgree xs[i] (vs[i]'(hsz ▸ hi)) (ws[i]'((hsz.trans hvw) ▸ hi))) :
      ShdAgree (.many xs) (.vec vs) (.vec ws)
  | agg {xs : Array Shd} {vs ws : Array Val} (hsz : xs.size = vs.size) (hvw : vs.size = ws.size)
      (hl : ∀ (i : Nat) (hi : i < xs.size),
        ShdAgree xs[i] (vs[i]'(hsz ▸ hi)) (ws[i]'((hsz.trans hvw) ▸ hi))) :
      ShdAgree (.many xs) (.agg vs) (.agg ws)

theorem shdAgree_refl : ∀ {s : Shd} {v : Val}, ShdShape s v → ShdAgree s v v
  | _, _, .one _ _ => .one fun _ => rfl
  | _, _, .vec hsz hl => .vec hsz rfl fun i hi => shdAgree_refl (hl i hi)
  | _, _, .agg hsz hl => .agg hsz rfl fun i hi => shdAgree_refl (hl i hi)

theorem shdAgree_of_allInexact : ∀ {s : Shd} {v w : Val},
    ShdShape s v → SameShape v w → s.allInexact → ShdAgree s v w
  | _, _, _, .one x _, _, hi => .one fun h => by rw [Shd.allInexact_one] at hi; simp [hi] at h
  | _, _, _, .vec hsz hsh, .vec hvw hss, hi =>
      .vec hsz hvw fun i hix =>
        shdAgree_of_allInexact (hsh i hix) (hss i (by omega)) (by unfold Shd.allInexact at hi; exact hi i hix)
  | _, _, _, .agg hsz hsh, .agg hvw hss, hi =>
      .agg hsz hvw fun i hix =>
        shdAgree_of_allInexact (hsh i hix) (hss i (by omega)) (by unfold Shd.allInexact at hi; exact hi i hix)
  | _, _, _, .vec _ _, .scalar h _, _ | _, _, _, .agg _ _, .scalar h _, _ => by simp [isScalarVal] at h

theorem shdAgree_shape : ∀ {s : Shd} {v w : Val}, ShdAgree s v w → ShdShape s v
  | _, _, _, .one _ => .one _ _
  | _, _, _, .vec hsz _ hl => .vec hsz fun i hi => shdAgree_shape (hl i hi)
  | _, _, _, .agg hsz _ hl => .agg hsz fun i hi => shdAgree_shape (hl i hi)

theorem shdAgree_eq_of_allBitsExact : ∀ {s : Shd} {v w : Val},
    ShdAgree s v w → s.allBitsExact = true → v = w
  | _, _, _, .one ha, he => ha (by simpa using he)
  | _, _, _, @ShdAgree.vec xs vs ws hsz hvw hl, he => by
    rw [Shd.allBitsExact_many, array_all_attach_iff] at he
    congr 1
    refine Array.ext hvw fun i h1 h2 => ?_
    have hi : i < xs.size := by omega
    exact shdAgree_eq_of_allBitsExact (hl i hi) (he i hi)
  | _, _, _, @ShdAgree.agg xs vs ws hsz hvw hl, he => by
    rw [Shd.allBitsExact_many, array_all_attach_iff] at he
    congr 1
    refine Array.ext hvw fun i h1 h2 => ?_
    have hi : i < xs.size := by omega
    exact shdAgree_eq_of_allBitsExact (hl i hi) (he i hi)

theorem shdAgree_get_vec {s : Shd} {vs ws : Array Val} (h : ShdAgree s (.vec vs) (.vec ws))
    {i : Nat} (hi : i < vs.size) (hi' : i < ws.size) :
    ShdAgree (s.get i) vs[i] ws[i] := by
  cases h with
  | one hx =>
    exact .one fun he => by
      have e := hx he
      injection e with heq
      subst heq; rfl
  | @vec xs _ _ hsz _ hl =>
    have hix : i < xs.size := by omega
    simp only [Shd.get, Array.getElem?_eq_getElem hix, Option.getD_some]
    exact hl i hix

theorem shdAgree_get_agg {s : Shd} {vs ws : Array Val} (h : ShdAgree s (.agg vs) (.agg ws))
    {i : Nat} (hi : i < vs.size) (hi' : i < ws.size) :
    ShdAgree (s.get i) vs[i] ws[i] := by
  cases h with
  | one hx =>
    exact .one fun he => by
      have e := hx he
      injection e with heq
      subst heq; rfl
  | @agg xs _ _ hsz _ hl =>
    have hix : i < xs.size := by omega
    simp only [Shd.get, Array.getElem?_eq_getElem hix, Option.getD_some]
    exact hl i hix

/-! ## Core `Shd` properties -/

/-- A clean shadow tree has exact bits at every scalar leaf. -/
theorem shd_clean_bitsExact : ∀ {s : Shd}, s.clean = true → s.allBitsExact = true
  | .one x, h => by
    unfold Shd.clean at h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    simp [Sh.bitsExact, h.1, h.2]
  | .many xs, h => by
    unfold Shd.clean at h
    rw [array_all_attach_iff] at h
    rw [Shd.allBitsExact_many, array_all_attach_iff]
    intro i hi
    have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    exact shd_clean_bitsExact (h i hi)

private theorem foldl_attach_join_bitsExact (xs : Array Shd) (init : Sh)
    (h : (xs.attach.foldl (fun a ⟨x, _⟩ => a.join x.summary) init).bitsExact = true) :
    init.bitsExact = true ∧ ∀ (i : Nat) (hi : i < xs.size), xs[i].summary.bitsExact = true := by
  rw [← Array.foldl_toList] at h
  suffices ∀ (l : List { x // x ∈ xs }) (acc : Sh),
      (l.foldl (fun a ⟨x, _⟩ => a.join x.summary) acc).bitsExact = true →
      acc.bitsExact = true ∧ ∀ p ∈ l, p.1.summary.bitsExact = true by
    obtain ⟨h1, h2⟩ := this xs.attach.toList init h
    refine ⟨h1, fun i hi => h2 ⟨xs[i], Array.getElem_mem hi⟩ ?_⟩
    rw [Array.mem_toList_iff]
    exact Array.mem_attach xs _
  intro l
  induction l with
  | nil => intro acc ha; exact ⟨ha, fun _ hp => nomatch hp⟩
  | cons p l ih =>
    intro acc ha
    simp only [List.foldl_cons] at ha
    obtain ⟨h1, h2⟩ := ih _ ha
    obtain ⟨h3, h4⟩ := join_bitsExact h1
    refine ⟨h3, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h4
    · exact h2 q hq

/-- If a shadow tree's summary has exact bits, every scalar leaf of the tree has exact bits. -/
theorem shd_summary_bitsExact : ∀ {s : Shd}, s.summary.bitsExact = true → s.allBitsExact = true
  | .one x, h => by simpa [Shd.summary] using h
  | .many xs, h => by
    unfold Shd.summary at h
    obtain ⟨-, hl⟩ := foldl_attach_join_bitsExact xs {} h
    rw [Shd.allBitsExact_many, array_all_attach_iff]
    intro i hi
    have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    exact shd_summary_bitsExact (hl i hi)

theorem shdAgree_summary {s : Shd} {v w : Val} (h : ShdAgree s v w) :
    bagree s.summary v w := fun he => shdAgree_eq_of_allBitsExact h (shd_summary_bitsExact he)

/-- Mapping an always-inexact scalar transform makes every leaf inexact. -/
theorem shd_map_allInexact {f : Sh → Sh} (hf : ∀ x, (f x).bitsExact = false) :
    ∀ s : Shd, (s.map f).allInexact
  | .one x => by unfold Shd.map; rw [Shd.allInexact_one]; exact hf x
  | .many xs => by
    unfold Shd.map Shd.allInexact
    intro i hi
    simp only [Array.size_map, Array.size_attach] at hi
    have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    simpa using shd_map_allInexact hf xs[i]

/-- Mapping an always-inexact scalar transform destroys `allBitsExact` on any non-empty tree. -/
theorem shd_map_not_bitsExact {f : Sh → Sh} (hf : ∀ x, (f x).bitsExact = false) :
    ∀ {s : Shd}, s.nonEmpty = true → (s.map f).allBitsExact = false
  | .one x, _ => by unfold Shd.map; simp [hf x]
  | .many xs, hne => by
    rw [Shd.nonEmpty_many, array_any_attach_iff] at hne
    obtain ⟨i, hi, hxi⟩ := hne
    unfold Shd.map
    rw [Shd.allBitsExact_many]
    cases hall : (xs.attach.map fun ⟨x, _⟩ => x.map f).attach.all (fun ⟨x, _⟩ => x.allBitsExact)
    · rfl
    · exfalso
      rw [array_all_attach_iff] at hall
      have h2 : (xs[i].map f).allBitsExact = true := by simpa using hall i (by simp [hi])
      have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
        simp only [Shd.many.sizeOf_spec]; omega
      have h1 := shd_map_not_bitsExact hf hxi
      rw [h1] at h2; cases h2

/-- Raising a non-empty shadow tree never leaves exact bits. -/
theorem shd_raise_not_bitsExact {s : Shd} (h : s.nonEmpty = true) :
    s.raise.allBitsExact = false :=
  shd_map_not_bitsExact (fun _ => rfl) h

/-- Approximating a non-empty shadow tree never leaves exact bits. -/
theorem shd_approx_not_bitsExact {s : Shd} (h : s.nonEmpty = true) :
    s.approx.allBitsExact = false :=
  shd_map_not_bitsExact approx_not_bitsExact h

theorem shd_join_inexact_right {b : Sh} (hb : b.bitsExact = false) :
    ∀ a : Shd, (a.join (.one b)).allInexact
  | .one x => by
    unfold Shd.join; rw [Shd.allInexact_one]
    cases h : (x.join b).bitsExact
    · rfl
    · have := (join_bitsExact h).2; simp [hb] at this
  | .many xs => by
    unfold Shd.join Shd.allInexact
    intro i hi
    simp only [Array.size_map, Array.size_attach] at hi
    have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    simpa using shd_join_inexact_right hb xs[i]

theorem shd_join_inexact_left {a : Sh} (ha : a.bitsExact = false) :
    ∀ b : Shd, ((Shd.one a).join b).allInexact
  | .one y => by
    unfold Shd.join; rw [Shd.allInexact_one]
    cases h : (a.join y).bitsExact
    · rfl
    · have := (join_bitsExact h).1; simp [ha] at this
  | .many ys => by
    unfold Shd.join Shd.allInexact
    intro i hi
    simp only [Array.size_map, Array.size_attach] at hi
    have : sizeOf ys[i] < sizeOf (Shd.many ys) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    simpa using shd_join_inexact_left ha ys[i]

theorem shd_join_shape : ∀ {a b : Shd} {v : Val},
    ShdShape a v → ShdShape b v → ShdShape (a.join b) v
  | _, _, _, .one _ _, .one _ _ => by unfold Shd.join; exact .one _ _
  | _, _, _, .vec hsz ha, .one b _ => by
    unfold Shd.join
    refine .vec (by simp [hsz]) fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shd_join_shape (ha i hi) (.one b _)
  | _, _, _, .agg hsz ha, .one b _ => by
    unfold Shd.join
    refine .agg (by simp [hsz]) fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shd_join_shape (ha i hi) (.one b _)
  | _, _, _, .one a _, .vec hsz hb => by
    unfold Shd.join
    refine .vec (by simp [hsz]) fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shd_join_shape (.one a _) (hb i hi)
  | _, _, _, .one a _, .agg hsz hb => by
    unfold Shd.join
    refine .agg (by simp [hsz]) fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shd_join_shape (.one a _) (hb i hi)
  | _, _, _, .vec hsz1 ha, .vec hsz2 hb => by
    unfold Shd.join
    refine .vec (by simp; omega) fun i hi => ?_
    simp only [Array.size_map, Array.size_zip, Array.size_attach] at hi
    simpa using shd_join_shape (ha i (by omega)) (hb i (by omega))
  | _, _, _, .agg hsz1 ha, .agg hsz2 hb => by
    unfold Shd.join
    refine .agg (by simp; omega) fun i hi => ?_
    simp only [Array.size_map, Array.size_zip, Array.size_attach] at hi
    simpa using shd_join_shape (ha i (by omega)) (hb i (by omega))

private theorem shd_join_bitsExact_left_one : ∀ {a : Shd} {y : Sh},
    (a.join (.one y)).allBitsExact = true → a.allBitsExact = true
  | .one _, _, h => by unfold Shd.join at h; simp at h ⊢; exact (join_bitsExact h).1
  | .many xs, y, h => by
    unfold Shd.join at h
    rw [Shd.allBitsExact_many, array_all_attach_iff] at h ⊢
    intro i hi
    have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    exact shd_join_bitsExact_left_one (by simpa using h i (by simp [hi]))

private theorem shd_join_bitsExact_right_one : ∀ {x : Sh} {b : Shd},
    ((Shd.one x).join b).allBitsExact = true → b.allBitsExact = true
  | _, .one _, h => by unfold Shd.join at h; simp at h ⊢; exact (join_bitsExact h).2
  | x, .many ys, h => by
    unfold Shd.join at h
    rw [Shd.allBitsExact_many, array_all_attach_iff] at h ⊢
    intro i hi
    have : sizeOf ys[i] < sizeOf (Shd.many ys) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    exact shd_join_bitsExact_right_one (by simpa using h i (by simp [hi]))

private theorem shd_join_bitsExact_one_of_ne_right : ∀ {a : Shd} {y : Sh},
    a.nonEmpty = true → (a.join (.one y)).allBitsExact = true → y.bitsExact = true
  | .one _, _, _, h => by unfold Shd.join at h; simp at h; exact (join_bitsExact h).2
  | .many xs, y, hne, h => by
    rw [Shd.nonEmpty_many, array_any_attach_iff] at hne
    obtain ⟨i, hi, hxi⟩ := hne
    unfold Shd.join at h
    rw [Shd.allBitsExact_many, array_all_attach_iff] at h
    have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    exact shd_join_bitsExact_one_of_ne_right hxi (by simpa using h i (by simp [hi]))

private theorem shd_join_bitsExact_one_of_ne_left : ∀ {x : Sh} {b : Shd},
    b.nonEmpty = true → ((Shd.one x).join b).allBitsExact = true → x.bitsExact = true
  | _, .one _, _, h => by unfold Shd.join at h; simp at h; exact (join_bitsExact h).1
  | x, .many ys, hne, h => by
    rw [Shd.nonEmpty_many, array_any_attach_iff] at hne
    obtain ⟨i, hi, hyi⟩ := hne
    unfold Shd.join at h
    rw [Shd.allBitsExact_many, array_all_attach_iff] at h
    have : sizeOf ys[i] < sizeOf (Shd.many ys) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
      simp only [Shd.many.sizeOf_spec]; omega
    exact shd_join_bitsExact_one_of_ne_left hyi (by simpa using h i (by simp [hi]))

/-- Element-wise `Shd.join` of two shadow trees matching a non-empty value shape has exact bits
only when both operands do. -/
theorem shd_join_bitsExact : ∀ {a b : Shd} {v : Val},
    ShdShape a v → ShdShape b v → v.allNonEmpty →
    (a.join b).allBitsExact = true → a.allBitsExact = true ∧ b.allBitsExact = true
  | _, _, _, .one _ _, .one _ _, _, h => by
    unfold Shd.join at h; simp at h ⊢; exact join_bitsExact h
  | _, _, _, ha@(.vec _ _), .one _ _, hv, h =>
      ⟨shd_join_bitsExact_left_one h,
       by simpa using shd_join_bitsExact_one_of_ne_right (shdShape_nonEmpty ha hv) h⟩
  | _, _, _, ha@(.agg _ _), .one _ _, hv, h =>
      ⟨shd_join_bitsExact_left_one h,
       by simpa using shd_join_bitsExact_one_of_ne_right (shdShape_nonEmpty ha hv) h⟩
  | _, _, _, .one _ _, hb@(.vec _ _), hv, h =>
      ⟨by simpa using shd_join_bitsExact_one_of_ne_left (shdShape_nonEmpty hb hv) h,
       shd_join_bitsExact_right_one h⟩
  | _, _, _, .one _ _, hb@(.agg _ _), hv, h =>
      ⟨by simpa using shd_join_bitsExact_one_of_ne_left (shdShape_nonEmpty hb hv) h,
       shd_join_bitsExact_right_one h⟩
  | _, _, _, .vec hsz1 ha, .vec hsz2 hb, hv, h => by
    simp only [Val.allNonEmpty] at hv
    unfold Shd.join at h
    rw [Shd.allBitsExact_many, array_all_attach_iff] at h
    rw [Shd.allBitsExact_many, Shd.allBitsExact_many, array_all_attach_iff, array_all_attach_iff]
    constructor
    · intro i hi
      have h' := h i (by simp; omega)
      simp only [Array.getElem_map, Array.getElem_zip, Array.getElem_attach] at h'
      exact (shd_join_bitsExact (ha i hi) (hb i (by omega)) (hv.2 i (by omega)) h').1
    · intro i hi
      have h' := h i (by simp; omega)
      simp only [Array.getElem_map, Array.getElem_zip, Array.getElem_attach] at h'
      exact (shd_join_bitsExact (ha i (by omega)) (hb i hi) (hv.2 i (by omega)) h').2
  | _, _, _, .agg hsz1 ha, .agg hsz2 hb, hv, h => by
    simp only [Val.allNonEmpty] at hv
    unfold Shd.join at h
    rw [Shd.allBitsExact_many, array_all_attach_iff] at h
    rw [Shd.allBitsExact_many, Shd.allBitsExact_many, array_all_attach_iff, array_all_attach_iff]
    constructor
    · intro i hi
      have h' := h i (by simp; omega)
      simp only [Array.getElem_map, Array.getElem_zip, Array.getElem_attach] at h'
      exact (shd_join_bitsExact (ha i hi) (hb i (by omega)) (hv.2 i (by omega)) h').1
    · intro i hi
      have h' := h i (by simp; omega)
      simp only [Array.getElem_map, Array.getElem_zip, Array.getElem_attach] at h'
      exact (shd_join_bitsExact (ha i (by omega)) (hb i hi) (hv.2 i (by omega)) h').2

/-- `markNew` never makes an inexact shadow tree have exact bits. -/
theorem markNew_bitsExact (line : Nat) : ∀ {s : Shd} {res : Val},
    ShdShape s res → (markNew line s res).allBitsExact = true → s.allBitsExact = true
  | .one x, res, _, h => by
    unfold markNew at h
    split at h
    · next hb _ =>
      simp only [Shd.allBitsExact_one, Sh.bitsExact, Bool.and_eq_true, beq_iff_eq] at h ⊢
      simp [h.1, hb]
    · cases res with
      | vec es =>
        dsimp only at h
        split at h
        · next hany =>
          rw [Array.any_eq_true] at hany
          obtain ⟨i, hi, _⟩ := hany
          rw [Shd.allBitsExact_many, array_all_attach_iff] at h
          have h1 := h i (by simp [hi])
          simp only [Array.getElem_map, Array.getElem_attach] at h1
          have : sizeOf es[i] < sizeOf (Val.vec es) := by
            have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
            simp only [Val.vec.sizeOf_spec]; omega
          exact markNew_bitsExact line (.one x es[i]) h1
        · exact h
      | agg es =>
        dsimp only at h
        split at h
        · next hany =>
          rw [Array.any_eq_true] at hany
          obtain ⟨i, hi, _⟩ := hany
          rw [Shd.allBitsExact_many, array_all_attach_iff] at h
          have h1 := h i (by simp [hi])
          simp only [Array.getElem_map, Array.getElem_attach] at h1
          have : sizeOf es[i] < sizeOf (Val.agg es) := by
            have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
            simp only [Val.agg.sizeOf_spec]; omega
          exact markNew_bitsExact line (.one x es[i]) h1
        · exact h
      | _ => exact h
  | .many xs, .vec es, hsh, h => by
    cases hsh with
    | vec hsz hsh =>
      unfold markNew at h
      rw [Shd.allBitsExact_many, array_all_attach_iff] at h ⊢
      intro i hi
      have h' := h i (by simp; omega)
      simp only [Array.getElem_map, Array.getElem_zip, Array.getElem_attach] at h'
      have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
        simp only [Shd.many.sizeOf_spec]; omega
      exact markNew_bitsExact line (hsh i hi) h'
  | .many xs, .agg es, hsh, h => by
    cases hsh with
    | agg hsz hsh =>
      unfold markNew at h
      rw [Shd.allBitsExact_many, array_all_attach_iff] at h ⊢
      intro i hi
      have h' := h i (by simp; omega)
      simp only [Array.getElem_map, Array.getElem_zip, Array.getElem_attach] at h'
      have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
        simp only [Shd.many.sizeOf_spec]; omega
      exact markNew_bitsExact line (hsh i hi) h'
  | .many _, .int .., h, _ | .many _, .flt .., h, _ | .many _, .ptr .., h, _
  | .many _, .poison .., h, _ | .many _, .undef .., h, _ => nomatch h
termination_by s res => (sizeOf s, sizeOf res)

private theorem shd_map_shape (f : Sh → Sh) : ∀ {s : Shd} {v : Val},
    ShdShape s v → ShdShape (s.map f) v
  | _, _, .one _ _ => by unfold Shd.map; exact .one _ _
  | _, _, .vec hsz hsh => by
    unfold Shd.map
    refine .vec (by simp [hsz]) fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shd_map_shape f (hsh i hi)
  | _, _, .agg hsz hsh => by
    unfold Shd.map
    refine .agg (by simp [hsz]) fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shd_map_shape f (hsh i hi)

private theorem foldl_shd_join_shape (l : List Shd) (init : Shd) {v : Val}
    (hi : ShdShape init v) (hl : ∀ a ∈ l, ShdShape a v) :
    ShdShape (l.foldl Shd.join init) v := by
  induction l generalizing init with
  | nil => exact hi
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    exact ih (init.join a) (shd_join_shape hi hl.1) hl.2

private theorem foldl_shd_join_bitsExact (l : List Shd) (init : Shd) {v : Val}
    (hi : ShdShape init v) (hl : ∀ a ∈ l, ShdShape a v) (hv : v.allNonEmpty)
    (h : (l.foldl Shd.join init).allBitsExact = true) :
    init.allBitsExact = true ∧ ∀ a ∈ l, a.allBitsExact = true := by
  induction l generalizing init with
  | nil => exact ⟨h, fun _ ha => nomatch ha⟩
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl ⊢
    obtain ⟨h1, h2⟩ := ih (init.join a) (shd_join_shape hi hl.1) hl.2 h
    obtain ⟨h3, h4⟩ := shd_join_bitsExact hi hl.1 hv h1
    exact ⟨h3, h4, h2⟩

/-- `opSh` gives exact bits across a non-empty value shape only when the operation is not
approximate and every operand has exact bits. -/
theorem opSh_bitsExact {line : Nat} {args : Array Shd} {res : Val} {approx : Bool}
    (hargs : ∀ a ∈ args.toList, ShdShape a res) (hres : res.allNonEmpty)
    (h : (opSh line args res approx).allBitsExact = true) :
    approx = false ∧ ∀ a ∈ args.toList, a.allBitsExact = true := by
  unfold opSh at h
  rw [← Array.foldl_toList] at h
  have hjsh : ShdShape (args.toList.foldl Shd.join .exact) res :=
    foldl_shd_join_shape args.toList .exact (.one _ _) hargs
  cases approx
  · simp only [Bool.false_eq_true, ite_false] at h
    have h1 := markNew_bitsExact line hjsh h
    exact ⟨rfl, (foldl_shd_join_bitsExact args.toList .exact (.one _ _) hargs hres h1).2⟩
  · simp only [ite_true] at h
    have h1 := markNew_bitsExact line (shd_map_shape _ hjsh) h
    have hne := shdShape_nonEmpty hjsh hres
    have h2 : (Shd.map Sh.approx (args.toList.foldl Shd.join .exact)).allBitsExact = false :=
      shd_approx_not_bitsExact hne
    rw [h2] at h1
    cases h1

/-- `freezeSh` has exact bits only when the input tree has exact bits and no poison-like value at
any leaf (every hardware garbage kind `keptByFreeze` varies between runs). -/
theorem freezeSh_bitsExact : ∀ {s : Shd},
    (freezeSh s).allBitsExact = true → s.allBitsExact = true ∧ s.noBad = true
  | .one x, h => by
    unfold freezeSh Shd.map at h
    simp only [Shd.allBitsExact_one, Shd.noBad_one] at h ⊢
    split at h
    · next b hb =>
      split at h
      · next hk =>
        have hv : b.kind.varies = true := by
          cases hbk : b.kind <;> simp_all [Kind.keptByFreeze, Kind.varies]
        simp [not_bitsExact_of_varies hb hv] at h
      · simp [Sh.bitsExact] at h
    · next hb => exact ⟨h, by simp [hb]⟩
  | .many xs, h => by
    unfold freezeSh Shd.map at h
    rw [Shd.allBitsExact_many, array_all_attach_iff] at h
    rw [Shd.allBitsExact_many, Shd.noBad_many, array_all_attach_iff, array_all_attach_iff]
    constructor
    · intro i hi
      have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
        simp only [Shd.many.sizeOf_spec]; omega
      exact (freezeSh_bitsExact (s := xs[i]) (by simpa [freezeSh] using h i (by simp [hi]))).1
    · intro i hi
      have : sizeOf xs[i] < sizeOf (Shd.many xs) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
        simp only [Shd.many.sizeOf_spec]; omega
      exact (freezeSh_bitsExact (s := xs[i]) (by simpa [freezeSh] using h i (by simp [hi]))).2

/-! ## Relational soundness matching `Sem.Eval` -/

theorem shdAgree_join_one_right : ∀ {a : Shd} {b : Sh} {v w : Val},
    ShdAgree a v w → ShdAgree (a.join (.one b)) v w
  | _, b, _, _, .one h => by unfold Shd.join; exact .one fun he => h (join_bitsExact he).1
  | _, b, _, _, .vec hsz hvw hl => by
    unfold Shd.join
    refine .vec (by simp [hsz]) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shdAgree_join_one_right (hl i hi)
  | _, b, _, _, .agg hsz hvw hl => by
    unfold Shd.join
    refine .agg (by simp [hsz]) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shdAgree_join_one_right (hl i hi)

theorem shdAgree_join_one_left : ∀ {a : Sh} {b : Shd} {v w : Val},
    ShdAgree b v w → ShdAgree ((Shd.one a).join b) v w
  | a, _, _, _, .one h => by unfold Shd.join; exact .one fun he => h (join_bitsExact he).2
  | a, _, _, _, .vec hsz hvw hl => by
    unfold Shd.join
    refine .vec (by simp [hsz]) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shdAgree_join_one_left (hl i hi)
  | a, _, _, _, .agg hsz hvw hl => by
    unfold Shd.join
    refine .agg (by simp [hsz]) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    simpa using shdAgree_join_one_left (hl i hi)

theorem shdAgree_join_left : ∀ {a b : Shd} {v w : Val},
    ShdAgree a v w → ShdShape b v → SameShape v w → ShdAgree (a.join b) v w
  | _, _, _, _, ha, .one _ _, _ => shdAgree_join_one_right ha
  | .one a, .many _, .vec vs, .vec ws, .one ha, .vec hsz hb, .vec hvw hss => by
    unfold Shd.join
    refine .vec (by simp [hsz]) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    have hai : ShdAgree (.one a) (vs[i]'(by omega)) (ws[i]'(by omega)) := .one fun hx => by
      have e := ha hx; injection e with he; subst he; rfl
    simpa using shdAgree_join_left hai (hb i hi) (hss i (by omega))
  | .one a, .many _, .agg vs, .agg ws, .one ha, .agg hsz hb, .agg hvw hss => by
    unfold Shd.join
    refine .agg (by simp [hsz]) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    have hai : ShdAgree (.one a) (vs[i]'(by omega)) (ws[i]'(by omega)) := .one fun hx => by
      have e := ha hx; injection e with he; subst he; rfl
    simpa using shdAgree_join_left hai (hb i hi) (hss i (by omega))
  | _, _, _, _, .vec hsz1 hvw ha, .vec hsz2 hb, .vec _ hss => by
    unfold Shd.join
    refine .vec (by simp; omega) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_zip, Array.size_attach] at hi
    simpa using shdAgree_join_left (ha i (by omega)) (hb i (by omega)) (hss i (by omega))
  | _, _, _, _, .agg hsz1 hvw ha, .agg hsz2 hb, .agg _ hss => by
    unfold Shd.join
    refine .agg (by simp; omega) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_zip, Array.size_attach] at hi
    simpa using shdAgree_join_left (ha i (by omega)) (hb i (by omega)) (hss i (by omega))
  | _, _, _, _, .one _, .vec _ _, .scalar h _ | _, _, _, _, .one _, .agg _ _, .scalar h _ => by
    simp [isScalarVal] at h
  | _, _, _, _, .vec _ _ _, .vec _ _, .scalar h _ | _, _, _, _, .agg _ _ _, .agg _ _, .scalar h _ => by
    simp [isScalarVal] at h

theorem shdAgree_join_right : ∀ {a b : Shd} {v w : Val},
    ShdAgree b v w → ShdShape a v → SameShape v w → ShdAgree (a.join b) v w
  | _, _, _, _, hb, .one _ _, _ => shdAgree_join_one_left hb
  | .many _, .one b, .vec vs, .vec ws, .one hb, .vec hsz ha, .vec hvw hss => by
    unfold Shd.join
    refine .vec (by simp [hsz]) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    have hbi : ShdAgree (.one b) (vs[i]'(by omega)) (ws[i]'(by omega)) := .one fun hx => by
      have e := hb hx; injection e with he; subst he; rfl
    simpa using shdAgree_join_right hbi (ha i hi) (hss i (by omega))
  | .many _, .one b, .agg vs, .agg ws, .one hb, .agg hsz ha, .agg hvw hss => by
    unfold Shd.join
    refine .agg (by simp [hsz]) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_attach] at hi
    have hbi : ShdAgree (.one b) (vs[i]'(by omega)) (ws[i]'(by omega)) := .one fun hx => by
      have e := hb hx; injection e with he; subst he; rfl
    simpa using shdAgree_join_right hbi (ha i hi) (hss i (by omega))
  | _, _, _, _, .vec hsz2 hvw hb, .vec hsz1 ha, .vec _ hss => by
    unfold Shd.join
    refine .vec (by simp; omega) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_zip, Array.size_attach] at hi
    simpa using shdAgree_join_right (hb i (by omega)) (ha i (by omega)) (hss i (by omega))
  | _, _, _, _, .agg hsz2 hvw hb, .agg hsz1 ha, .agg _ hss => by
    unfold Shd.join
    refine .agg (by simp; omega) hvw fun i hi => ?_
    simp only [Array.size_map, Array.size_zip, Array.size_attach] at hi
    simpa using shdAgree_join_right (hb i (by omega)) (ha i (by omega)) (hss i (by omega))
  | _, _, _, _, .one _, .vec _ _, .scalar h _ | _, _, _, _, .one _, .agg _ _, .scalar h _ => by
    simp [isScalarVal] at h
  | _, _, _, _, .vec _ _ _, .vec _ _, .scalar h _ | _, _, _, _, .agg _ _ _, .agg _ _, .scalar h _ => by
    simp [isScalarVal] at h

/-- An `i1` condition value: its low bit agrees with being non-zero (true for `0` and `1`, and
lane-wise for `i1` vectors). -/
def ValidCond : Val → Prop
  | .int _ x => (x &&& 1 != 0) = (x != 0)
  | .vec es => ∀ (i : Nat) (hi : i < es.size), ValidCond es[i]
  | _ => True

private theorem pick_agree {sc : Sh} {x : UInt64} {w : Nat} {c2 : Val}
    {st sf : Shd} {t1 t2 f1 f2 r2 : Val}
    (hc : bagree sc (.int w x) c2)
    (hbool : (x &&& 1 != 0) = (x != 0))
    (ht : ShdAgree st t1 t2) (hf : ShdAgree sf f1 f2)
    (hsh2 : SameShape (if x != 0 then t1 else f1) r2)
    (heq : c2 = .int w x → r2 = if x &&& 1 != 0 then t2 else f2) :
    ShdAgree
      (match sc.bad with
       | some bd =>
         if !bd.kind.varies && !bd.taint then (Shd.one sc).join (if x != 0 then st else sf)
         else .one sc
       | none => (if x != 0 then st else sf).join (.one { sc with bad := none }))
      (if x != 0 then t1 else f1) r2 := by
  have hsh_chosen : ShdShape (if x != 0 then st else sf) (if x != 0 then t1 else f1) := by
    split
    · exact shdAgree_shape ht
    · exact shdAgree_shape hf
  cases hbd : sc.bad with
  | none =>
    by_cases hbe : sc.bitsExact = true
    · have hc2 := hc hbe
      have hr2 := heq hc2.symm
      rw [hbool] at hr2; subst hr2
      cases hx : (x != 0)
      · exact shdAgree_join_one_right hf
      · exact shdAgree_join_one_right ht
    · have hbe' : ({ sc with bad := none } : Sh).bitsExact = false := by
        cases h : sc.bitsExact
        · simp [Sh.bitsExact, hbd] at h ⊢; exact h
        · exact absurd h hbe
      exact shdAgree_of_allInexact (shd_join_shape hsh_chosen (.one _ _)) hsh2
        (shd_join_inexact_right hbe' _)
  | some bd =>
    dsimp only
    by_cases hnv : (!bd.kind.varies && !bd.taint) = true
    · simp only [hnv, ite_true]
      by_cases hbe : sc.bitsExact = true
      · have hc2 := hc hbe
        have hr2 := heq hc2.symm
        rw [hbool] at hr2; subst hr2
        cases hx : (x != 0)
        · exact shdAgree_join_one_left hf
        · exact shdAgree_join_one_left ht
      · have hbe' : sc.bitsExact = false := by cases h : sc.bitsExact <;> simp_all
        exact shdAgree_of_allInexact (shd_join_shape (.one _ _) hsh_chosen) hsh2
          (shd_join_inexact_left hbe' _)
    · simp only [hnv, Bool.false_eq_true, ite_false]
      refine .one fun hbe => ?_
      simp only [Sh.bitsExact, hbd, Option.all_some, Bool.and_eq_true] at hbe
      exact absurd (by simp [hbe.2]) hnv

private theorem array_mapM_ok_getElem {α β : Type} {f : α → R β} {as : Array α} {bs : Array β}
    (h : as.mapM f = .ok bs) :
    ∃ hsz : bs.size = as.size, ∀ (i : Nat) (hi : i < as.size), f as[i] = .ok (bs[i]'(hsz.symm ▸ hi)) := by
  have hL : as.toList.mapM f = .ok bs.toList := by
    rw [Array.mapM_eq_mapM_toList] at h
    cases hm : as.toList.mapM f with
    | error e => simp [hm, Functor.map, Except.map] at h
    | ok l =>
      simp only [hm, Functor.map, Except.map, Except.ok.injEq] at h
      rw [← h]
  suffices ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys →
      ∃ hlen : ys.length = xs.length, ∀ (i : Nat) (hi : i < xs.length), f xs[i] = .ok (ys[i]'(hlen.symm ▸ hi)) by
    obtain ⟨hlen, hget⟩ := this as.toList bs.toList hL
    have hsz : bs.size = as.size := by simpa using hlen
    exact ⟨hsz, fun i hi => by
      have hg := hget i (by simpa using hi)
      simpa using hg⟩
  intro xs
  induction xs with
  | nil =>
    intro ys hm
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
    subst hm; exact ⟨rfl, fun _ hi => nomatch hi⟩
  | cons a xs ih =>
    intro ys hm
    simp only [List.mapM_cons, bind, Except.bind] at hm
    cases hfa : f a with
    | error e => simp [hfa] at hm
    | ok b =>
      simp only [hfa] at hm
      cases hfx : xs.mapM f with
      | error e => simp [hfx] at hm
      | ok bs' =>
        simp only [hfx, pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        obtain ⟨hlen, hget⟩ := ih bs' hfx
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hfa
        | succ i => simpa using hget i (by simp at hi; omega)

/-- Relational soundness of `selectSh` matching `Eval.selectVal`, covering both scalar and vector
`select` (including poison and undef conditions). -/
theorem selectSh_agree {c t f : Shd} {c1 c2 t1 t2 f1 f2 pz r1 r2 : Val}
    (hc : ShdAgree c c1 c2) (ht : ShdAgree t t1 t2) (hf : ShdAgree f f1 f2)
    (hvc : ValidCond c1)
    (hsh_tf : SameShape t1 f1) (hsh_pz : SameShape t1 pz) (hsh_r : SameShape r1 r2)
    (h1 : selectVal c1 t1 f1 pz = .ok r1) (h2 : selectVal c2 t2 f2 pz = .ok r2) :
    ShdAgree (selectSh c t f c1) r1 r2 := by
  unfold selectSh
  cases c1 with
  | int w x =>
    simp only [selectVal, pure, Except.pure, Except.ok.injEq] at h1
    subst h1
    simp only [ValidCond] at hvc
    rw [hvc] at hsh_r ⊢
    cases hc with
    | one hsc =>
      exact pick_agree hsc hvc ht hf hsh_r fun hc2 => by
        rw [hc2] at h2; simp only [selectVal, pure, Except.pure, Except.ok.injEq] at h2; exact h2.symm
  | vec es1 =>
    simp only [selectVal] at h1
    cases t1 with
    | vec ts1 =>
      cases f1 with
      | vec fs1 =>
        dsimp only at h1
        split at h1
        · next hsz1 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hsz1
          simp only [Functor.map, Except.map] at h1
          split at h1
          · cases h1
          · next rs1 hm1 =>
            simp only [Except.ok.injEq] at h1
            subst h1
            obtain ⟨hrs1_sz, hrs1_get⟩ := array_mapM_ok_getElem hm1
            simp only [List.size_toArray, List.length_range] at hrs1_sz
            cases hsh_r with
            | scalar hv _ => simp [isScalarVal] at hv
            | vec hrs_eq hrs_ss =>
              rename_i rs2
              cases c2 with
              | vec es2 =>
                cases t2 with
                | vec ts2 =>
                  cases f2 with
                  | vec fs2 =>
                    simp only [selectVal] at h2
                    split at h2
                    · next hsz2 =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hsz2
                      simp only [Functor.map, Except.map] at h2
                      split at h2
                      · cases h2
                      · next rs2' hm2 =>
                        simp only [Except.ok.injEq] at h2
                        injection h2 with hreq; subst hreq
                        obtain ⟨hrs2_sz, hrs2_get⟩ := array_mapM_ok_getElem hm2
                        simp only [List.size_toArray, List.length_range] at hrs2_sz
                        have hlane : ∀ (i : Nat) (hi : i < es1.size) (sc : Sh),
                            bagree sc es1[i] (es2[i]'(by omega)) →
                            ShdAgree
                              (match es1[i] with
                               | .int _ x =>
                                 match sc.bad with
                                 | some bd =>
                                   if !bd.kind.varies && !bd.taint then
                                     (Shd.one sc).join (if x != 0 then t.get i else f.get i)
                                   else .one sc
                                 | none => (if x != 0 then t.get i else f.get i).join (.one { sc with bad := none })
                               | _ => .one sc.raise)
                              (rs1[i]'(by omega)) (rs2'[i]'(by omega)) := by
                          intro i hi sc hci
                          have hg1 := hrs1_get i (by simp; omega)
                          simp only [List.getElem_toArray, List.getElem_range] at hg1
                          have hg2 := hrs2_get i (by simp; omega)
                          simp only [List.getElem_toArray, List.getElem_range] at hg2
                          have hti := shdAgree_get_vec ht (by omega : i < ts1.size) (by omega : i < ts2.size)
                          have hfi := shdAgree_get_vec hf (by omega : i < fs1.size) (by omega : i < fs2.size)
                          have hvi : ValidCond es1[i] := by simp only [ValidCond] at hvc; exact hvc i hi
                          cases he1 : es1[i] with
                          | int w x =>
                            rw [he1] at hvi hci
                            simp only [ValidCond] at hvi
                            have he1' : es1[i]! = .int w x := by simp [getElem!_pos, hi, he1]
                            rw [he1'] at hg1
                            simp only [pure, Except.pure, Except.ok.injEq] at hg1
                            have hts1 : ts1[i]! = ts1[i]'(by omega) := by simp [getElem!_pos, show i < ts1.size by omega]
                            have hfs1 : fs1[i]! = fs1[i]'(by omega) := by simp [getElem!_pos, show i < fs1.size by omega]
                            rw [hts1, hfs1, hvi] at hg1
                            rw [← hg1]
                            exact pick_agree hci hvi hti hfi
                              (by rw [hg1]; exact hrs_ss i (by omega)) fun hc2 => by
                                have he2' : es2[i]! = .int w x := by simp [getElem!_pos, show i < es2.size by omega, hc2]
                                rw [he2'] at hg2
                                simp only [pure, Except.pure, Except.ok.injEq] at hg2
                                have hts2 : ts2[i]! = ts2[i]'(by omega) := by simp [getElem!_pos, show i < ts2.size by omega]
                                have hfs2 : fs2[i]! = fs2[i]'(by omega) := by simp [getElem!_pos, show i < fs2.size by omega]
                                rw [hts2, hfs2] at hg2; exact hg2.symm
                          | wide _ _ _ | flt _ _ | ptr _ _ | poison _ | undef _ | vec _ | agg _ =>
                            exact .one fun hbe => by simp [Sh.raise, Sh.bitsExact] at hbe
                        cases hc with
                        | one hsc =>
                          refine .vec (by simp [hrs1_sz]) hrs_eq fun i hi => ?_
                          simp only [Array.size_mapIdx] at hi
                          simp only [Array.getElem_mapIdx]
                          have hci : bagree _ es1[i] (es2[i]'(by omega)) := fun hbe => by
                            have e := hsc hbe; injection e with he; subst he; rfl
                          exact hlane i hi _ hci
                        | @vec cs _ _ hcs _ hcl =>
                          refine .vec (by simp [hrs1_sz]) hrs_eq fun i hi => ?_
                          simp only [Array.size_mapIdx] at hi
                          simp only [Array.getElem_mapIdx]
                          have hics : i < cs.size := by omega
                          simp only [Array.getElem?_eq_getElem hics, Option.getD_some]
                          exact hlane i hi _ (shdAgree_summary (hcl i hics))
                    · simp at h2
                  | _ => simp [selectVal] at h2
                | _ => simp [selectVal] at h2
              | _ =>
                cases hc with
                | one hsc =>
                  rename_i sc
                  have hsc_inex : sc.bitsExact = false := by
                    cases h : sc.bitsExact
                    · rfl
                    · have := hsc h; cases this
                  refine .vec (by simp [hrs1_sz]) hrs_eq fun i hi => ?_
                  simp only [Array.size_mapIdx] at hi
                  simp only [Array.getElem_mapIdx]
                  have hg1 := hrs1_get i (by simp; omega)
                  simp only [List.getElem_toArray, List.getElem_range] at hg1
                  have hvi : ValidCond es1[i] := by simp only [ValidCond] at hvc; exact hvc i hi
                  cases he1 : es1[i] with
                  | int w x =>
                    rw [he1] at hvi
                    simp only [ValidCond] at hvi
                    have he1' : es1[i]! = .int w x := by simp [getElem!_pos, hi, he1]
                    rw [he1'] at hg1
                    simp only [pure, Except.pure, Except.ok.injEq] at hg1
                    have hts1 : ts1[i]! = ts1[i]'(by omega) := by simp [getElem!_pos, show i < ts1.size by omega]
                    have hfs1 : fs1[i]! = fs1[i]'(by omega) := by simp [getElem!_pos, show i < fs1.size by omega]
                    rw [hts1, hfs1, hvi] at hg1
                    rw [← hg1]
                    have hti_sh : ShdShape (t.get i) (ts1[i]'(by omega)) := by
                      cases shdAgree_shape ht with
                      | one _ _ => exact .one _ _
                      | @vec xs _ hts htl =>
                        have hix : i < xs.size := by omega
                        simp only [Shd.get, Array.getElem?_eq_getElem hix, Option.getD_some]
                        exact htl i hix
                    have hfi_sh : ShdShape (f.get i) (fs1[i]'(by omega)) := by
                      cases shdAgree_shape hf with
                      | one _ _ => exact .one _ _
                      | @vec xs _ hfs hfl =>
                        have hix : i < xs.size := by omega
                        simp only [Shd.get, Array.getElem?_eq_getElem hix, Option.getD_some]
                        exact hfl i hix
                    have hch_sh : ShdShape (if x != 0 then t.get i else f.get i)
                        (if x != 0 then ts1[i]'(by omega) else fs1[i]'(by omega)) := by
                      split <;> assumption
                    have hres : ShdAgree
                        (match sc.bad with
                         | some bd =>
                           if !bd.kind.varies && !bd.taint then (Shd.one sc).join (if x != 0 then t.get i else f.get i)
                           else .one sc
                         | none => (if x != 0 then t.get i else f.get i).join (.one { sc with bad := none }))
                        (if x != 0 then ts1[i]'(by omega) else fs1[i]'(by omega))
                        (rs2[i]'(by omega)) := by
                      cases hbd : sc.bad with
                      | none =>
                        have hbe' : ({ sc with bad := none } : Sh).bitsExact = false := by
                          simpa [Sh.bitsExact, hbd] using hsc_inex
                        exact shdAgree_of_allInexact (shd_join_shape hch_sh (.one _ _))
                          (by rw [hg1]; exact hrs_ss i (by omega)) (shd_join_inexact_right hbe' _)
                      | some bd =>
                        dsimp only
                        split
                        · exact shdAgree_of_allInexact (shd_join_shape (.one _ _) hch_sh)
                            (by rw [hg1]; exact hrs_ss i (by omega)) (shd_join_inexact_left hsc_inex _)
                        · exact .one fun hbe => by rw [hsc_inex] at hbe; cases hbe
                    exact hres
                  | wide _ _ _ | flt _ _ | ptr _ _ | poison _ | undef _ | vec _ | agg _ =>
                    exact .one fun hbe => by simp [Sh.raise, Sh.bitsExact] at hbe
        · simp at h1
      | _ => simp at h1
    | _ => simp at h1
  | poison ty =>
    simp only [selectVal, pure, Except.pure, Except.ok.injEq] at h1
    subst h1
    have hsh_t_pz : ShdShape t pz := shdShape_of_sameShape (shdAgree_shape ht) hsh_pz
    have hsh_f_pz : ShdShape f pz :=
      shdShape_of_sameShape (shdAgree_shape hf) (hsh_tf.symm.trans hsh_pz)
    suffices ShdAgree ((t.join f).join (.one c.summary)) pz r2 by cases c <;> exact this
    by_cases hcs : c.summary.bitsExact = true
    · have hc2 : c2 = .poison ty := (shdAgree_summary hc hcs).symm
      rw [hc2] at h2
      simp only [selectVal, pure, Except.pure, Except.ok.injEq] at h2
      subst h2
      exact shdAgree_refl (shd_join_shape (shd_join_shape hsh_t_pz hsh_f_pz) (.one c.summary pz))
    · have hcs' : c.summary.bitsExact = false := by cases h : c.summary.bitsExact <;> simp_all
      exact shdAgree_of_allInexact (shd_join_shape (shd_join_shape hsh_t_pz hsh_f_pz) (.one c.summary pz))
        hsh_r (shd_join_inexact_right hcs' (t.join f))
  | undef ty =>
    simp only [selectVal, pure, Except.pure, Except.ok.injEq] at h1
    subst h1
    have hsh_t_f1 : ShdShape t f1 := shdShape_of_sameShape (shdAgree_shape ht) hsh_tf
    have hsh_f_f1 : ShdShape f f1 := shdAgree_shape hf
    suffices ShdAgree ((t.join f).join (.one c.summary)) f1 r2 by cases c <;> exact this
    by_cases hcs : c.summary.bitsExact = true
    · have hc2 : c2 = .undef ty := (shdAgree_summary hc hcs).symm
      rw [hc2] at h2
      simp only [selectVal, pure, Except.pure, Except.ok.injEq] at h2
      subst h2
      exact shdAgree_join_one_right (shdAgree_join_right hf hsh_t_f1 hsh_r)
    · have hcs' : c.summary.bitsExact = false := by cases h : c.summary.bitsExact <;> simp_all
      exact shdAgree_of_allInexact (shd_join_shape (shd_join_shape hsh_t_f1 hsh_f_f1) (.one c.summary f1))
        hsh_r (shd_join_inexact_right hcs' (t.join f))
  | wide _ _ _ | flt _ _ | ptr _ _ | agg _ => simp [selectVal] at h1

/-- `Eval.step`'s `.extractelement` value rule on a vector `es`. -/
def extractElemVal (es : Array Val) (iv pz : Val) : Option Val :=
  match iv with
  | .poison _ => some pz
  | _ => (indexOf iv).map fun k => es.getD k pz

/-- `Eval.step`'s `.insertelement` value rule on a vector `es`. -/
def insertElemVal (es : Array Val) (e iv pz : Val) : Option Val :=
  match iv with
  | .poison _ => some pz
  | _ => (indexOf iv).map fun k => if k < es.size then .vec (es.set! k e) else pz

/-- Relational soundness of `extractElementSh` matching `Eval.step`'s `.extractelement`. -/
theorem extractElementSh_agree {line : Nat} {v i : Shd} {es1 es2 : Array Val} {i1 i2 pz r1 r2 : Val}
    (hv : ShdAgree v (.vec es1) (.vec es2)) (hi : ShdAgree i i1 i2)
    (hsz : es1.size = es2.size) (hsh_r : SameShape r1 r2)
    (h1 : extractElemVal es1 i1 pz = some r1) (h2 : extractElemVal es2 i2 pz = some r2) :
    ShdAgree (extractElementSh line v i es1.size i1) r1 r2 := by
  unfold extractElementSh
  cases i1 with
  | int w k =>
    dsimp only
    simp only [extractElemVal, indexOf, Option.map_some, Option.some.injEq] at h1
    subst h1
    split
    · next hlt =>
      have hg1 : es1.getD k.toNat pz = es1[k.toNat]'hlt := by simp [Array.getD, hlt]
      rw [hg1] at hsh_r
      change ShdAgree ((v.get k.toNat).join (.one i.summary)) (es1[k.toNat]'hlt) r2
      by_cases hbe : i.summary.bitsExact = true
      · have hi2 : i2 = .int w k := (shdAgree_summary hi hbe).symm
        rw [hi2] at h2
        simp only [extractElemVal, indexOf, Option.map_some, Option.some.injEq] at h2
        subst h2
        have hlt2 : k.toNat < es2.size := by omega
        have hg2 : es2.getD k.toNat pz = es2[k.toNat]'hlt2 := by simp [Array.getD, hlt2]
        rw [hg2]
        exact shdAgree_join_one_right (shdAgree_get_vec hv hlt hlt2)
      · have hbe' : i.summary.bitsExact = false := by cases h : i.summary.bitsExact <;> simp_all
        have hsh_v : ShdShape (v.get k.toNat) (es1[k.toNat]'hlt) := by
          cases shdAgree_shape hv with
          | one _ _ => exact .one _ _
          | @vec xs _ hvs hvl =>
            have hix : k.toNat < xs.size := by omega
            simp only [Shd.get, Array.getElem?_eq_getElem hix, Option.getD_some]
            exact hvl k.toNat hix
        exact shdAgree_of_allInexact (shd_join_shape hsh_v (.one i.summary (es1[k.toNat]'hlt))) hsh_r
          (shd_join_inexact_right hbe' (v.get k.toNat))
    · exact .one fun hbe => by simp [Sh.bitsExact, Kind.varies] at hbe
  | poison ty =>
    simp only [extractElemVal, Option.some.injEq] at h1
    subst h1
    refine .one fun hbe => ?_
    obtain ⟨hbi, _⟩ := join_bitsExact hbe
    have hi2 : i2 = .poison ty := (shdAgree_summary hi hbi).symm
    rw [hi2] at h2
    simp only [extractElemVal, Option.some.injEq] at h2
    exact h2
  | undef ty =>
    simp only [extractElemVal, Option.map_eq_some_iff] at h1
    obtain ⟨k1, hk1, hr1⟩ := h1
    subst hr1
    refine .one fun hbe => ?_
    obtain ⟨hbi, hbv⟩ := join_bitsExact hbe
    have hi2 : i2 = .undef ty := (shdAgree_summary hi hbi).symm
    have hveq : Val.vec es1 = Val.vec es2 := shdAgree_summary hv hbv
    injection hveq with heq; subst heq
    rw [hi2] at h2
    simp only [extractElemVal, hk1, Option.map_some, Option.some.injEq] at h2
    exact h2
  | wide _ _ _ | flt _ _ | ptr _ _ | vec _ | agg _ =>
    simp [extractElemVal, indexOf] at h1

/-- Relational soundness of `insertElementSh` matching `Eval.step`'s `.insertelement`. -/
theorem insertElementSh_agree {line : Nat} {v e i : Shd} {es1 es2 : Array Val}
    {e1 e2 i1 i2 pz r1 r2 : Val}
    (hv : ShdAgree v (.vec es1) (.vec es2)) (he : ShdAgree e e1 e2) (hi : ShdAgree i i1 i2)
    (hsz : es1.size = es2.size)
    (he_sc : isScalarVal e1 = true) (hvs_sc : ∀ (j : Nat) (hj : j < es1.size), isScalarVal es1[j] = true)
    (hsh_pz : SameShape (.vec es1) pz) (hsh_r : SameShape r1 r2)
    (h1 : insertElemVal es1 e1 i1 pz = some r1) (h2 : insertElemVal es2 e2 i2 pz = some r2) :
    ShdAgree (insertElementSh line v e i es1.size i1) r1 r2 := by
  unfold insertElementSh
  cases i1 with
  | int w k =>
    simp only [insertElemVal, indexOf, Option.map_some, Option.some.injEq] at h1
    subst h1
    by_cases hlt : k.toNat < es1.size
    · simp only [hlt, ite_true] at hsh_r ⊢
      by_cases hbe : i.summary.bitsExact = true
      · simp only [hbe, Bool.not_true, Bool.false_eq_true, ite_false]
        have hi2 : i2 = .int w k := (shdAgree_summary hi hbe).symm
        rw [hi2] at h2
        simp only [insertElemVal, indexOf, Option.map_some, Option.some.injEq] at h2
        have hlt2 : k.toNat < es2.size := by omega
        simp only [hlt2, ite_true] at h2
        subst h2
        split
        · next hcl =>
          simp only [Bool.and_eq_true] at hcl
          have hv_eq := shdAgree_eq_of_allBitsExact hv (shd_clean_bitsExact hcl.1.1)
          have he_eq := shdAgree_eq_of_allBitsExact he (shd_clean_bitsExact hcl.1.2)
          injection hv_eq with hes; subst hes; subst he_eq
          exact .one fun _ => rfl
        · refine .vec (by simp) (by simp [hsz]) fun j hj => ?_
          simp only [Array.size_map, Array.size_range] at hj
          simp only [Array.getElem_map, Array.getElem_range]
          by_cases hjk : j = k.toNat
          · subst hjk
            simp only [beq_self_eq_true, ite_true, Array.set!_eq_setIfInBounds,
              Array.getElem_setIfInBounds, hlt, hlt2]
            exact shdAgree_join_one_right he
          · have hne : (j == k.toNat) = false := beq_false_of_ne hjk
            have hne' : k.toNat ≠ j := Ne.symm hjk
            simp only [hne, Bool.false_eq_true, ite_false]
            rw [getElem_set!_ne es1 k.toNat j e1 _ hne', getElem_set!_ne es2 k.toNat j e2 _ hne']
            exact shdAgree_get_vec hv hj (by omega)
      · have hbe' : i.summary.bitsExact = false := by cases h : i.summary.bitsExact <;> simp_all
        simp only [hbe', Bool.not_false, ite_true]
        refine .one fun hres => ?_
        have h2' := (join_bitsExact hres).2
        split at h2'
        · simp [Sh.bitsExact] at h2'
        · rw [hbe'] at h2'; cases h2'
    · simp only [hlt, ite_false] at hsh_r ⊢
      cases hsh_pz with
      | scalar hv' _ => simp [isScalarVal] at hv'
      | vec hps _ =>
        cases hsh_r with
        | scalar hv' _ => simp [isScalarVal] at hv'
        | vec hrs _ =>
          refine .vec (by simp [hps]) hrs fun j hj => ?_
          simp only [Array.getElem_replicate]
          exact .one fun hbe => by simp [Sh.bitsExact, Kind.varies] at hbe
  | poison ty =>
    simp only [insertElemVal, Option.some.injEq] at h1
    subst h1
    refine .one fun hbe => ?_
    obtain ⟨hbi, _⟩ := join_bitsExact hbe
    have hi2 : i2 = .poison ty := (shdAgree_summary hi hbi).symm
    rw [hi2] at h2
    simp only [insertElemVal, Option.some.injEq] at h2
    exact h2
  | undef ty =>
    simp only [insertElemVal, Option.map_eq_some_iff] at h1
    obtain ⟨k1, hk1, hr1⟩ := h1
    subst hr1
    refine .one fun hbe => ?_
    obtain ⟨hbi, hve⟩ := join_bitsExact hbe
    have hi2 : i2 = .undef ty := (shdAgree_summary hi hbi).symm
    have hve' : (v.join e).allBitsExact = true := shd_summary_bitsExact hve
    rw [hi2] at h2
    simp only [insertElemVal, hk1, Option.map_some, Option.some.injEq] at h2
    by_cases hlt : k1 < es1.size
    · have hlt2 : k1 < es2.size := by omega
      simp only [hlt, hlt2, ite_true] at h2 ⊢
      subst h2
      cases he with
      | vec _ _ _ => simp [isScalarVal] at he_sc
      | agg _ _ _ => simp [isScalarVal] at he_sc
      | one hse =>
        have hv_ne : v.nonEmpty = true := by
          have hsc_ne : ∀ {s : Shd} {w : Val}, ShdShape s w → isScalarVal w = true → s.nonEmpty = true := by
            intro s w hsw hsc
            cases hsw with
            | one _ _ => simp
            | vec _ _ => simp [isScalarVal] at hsc
            | agg _ _ => simp [isScalarVal] at hsc
          cases shdAgree_shape hv with
          | one _ _ => simp
          | vec hxs hxl =>
            rw [Shd.nonEmpty_many, array_any_attach_iff]
            exact ⟨0, by omega, hsc_ne (hxl 0 (by omega)) (hvs_sc 0 (by omega))⟩
        have hv_ex := shd_join_bitsExact_left_one hve'
        have he_ex := shd_join_bitsExact_one_of_ne_right hv_ne hve'
        have hveq := shdAgree_eq_of_allBitsExact hv hv_ex
        have heeq := hse he_ex
        injection hveq with hes; subst hes; subst heeq; rfl
    · have hlt2 : ¬ k1 < es2.size := by omega
      simp only [hlt, hlt2, ite_false] at h2 ⊢
      exact h2
  | wide _ _ _ | flt _ _ | ptr _ _ | vec _ | agg _ =>
    simp [insertElemVal, indexOf] at h1

/-! ## `shuffleSh` soundness -/

private theorem shuffleFill_spec (as bs : Array Val) (mask : Array (Option Nat)) (ud : Val)
    (keep : Nat) (hkeep1 : keep = 1 → mask.size = bs.size)
    (hkeep2 : keep = 2 → mask.size = as.size)
    (i : Nat) (out res : Array Val)
    (hsz : out.size = mask.size)
    (hpre : ∀ (j : Nat) (_hj : j < i) (hm : j < mask.size),
      (∀ k, mask[j] = some k → k < as.size + bs.size) ∧
      out[j]'(by omega) = match mask[j] with
        | some k => if k < as.size then as[k]! else bs[k - as.size]!
        | none => ud)
    (hbase : ∀ (j : Nat) (_hj : i ≤ j) (hm : j < mask.size),
      (keep = 0 → out[j]'(by omega) = ud) ∧
      ((hk : keep = 1) → out[j]'(by omega) = bs[j]'(by have := hkeep1 hk; omega)) ∧
      ((hk : keep = 2) → out[j]'(by omega) = as[j]'(by have := hkeep2 hk; omega)))
    (hrun : shuffleFill as bs mask ud keep i out = some res) :
    ∃ hres : res.size = mask.size,
      ∀ (j : Nat) (hj : j < mask.size),
        (∀ k, mask[j] = some k → k < as.size + bs.size) ∧
        res[j]'(by omega) = match mask[j] with
          | some k => if k < as.size then as[k]! else bs[k - as.size]!
          | none => ud := by
  unfold shuffleFill at hrun
  split at hrun
  · next hi =>
    cases hm : mask[i] with
    | some k =>
      simp only [hm] at hrun
      by_cases hka : k < as.size
      · simp only [hka, ite_true] at hrun
        by_cases hskip : (keep == 2 && k == i) = true
        · simp only [hskip, ite_true] at hrun
          simp only [Bool.and_eq_true, beq_iff_eq] at hskip
          exact shuffleFill_spec as bs mask ud keep hkeep1 hkeep2 (i + 1) out res hsz
            (fun j hj hjm => by
              by_cases hji : j < i
              · exact hpre j hji hjm
              · have e : j = i := by omega
                subst e
                refine ⟨fun k' hk' => by rw [hm] at hk'; cases hk'; omega, ?_⟩
                have h2 := (hbase j (Nat.le_refl _) hjm).2.2 hskip.1
                have hja : j < as.size := by omega
                simp [hm, hskip.2, h2, hja, getElem!_pos])
            (fun j hj hjm => hbase j (by omega) hjm) hrun
        · simp only [hskip, Bool.false_eq_true, ite_false] at hrun
          exact shuffleFill_spec as bs mask ud keep hkeep1 hkeep2 (i + 1) (out.set! i as[k]!) res
            (by simp [hsz])
            (fun j hj hjm => by
              by_cases e : i = j
              · subst e
                rw [getElem_set!_self]
                exact ⟨(fun k' hk' => by rw [hm] at hk'; cases hk'; omega), by simp [hm, hka]⟩
              · rw [getElem_set!_ne _ _ _ _ _ e]
                exact hpre j (by omega) hjm)
            (fun j hj hjm => by
              have e : i ≠ j := by omega
              rw [getElem_set!_ne _ _ _ _ _ e]
              exact hbase j (by omega) hjm) hrun
      · simp only [hka, ite_false] at hrun
        by_cases hkb : k < as.size + bs.size
        · simp only [hkb, ite_true] at hrun
          by_cases hskip : (keep == 1 && k == as.size + i) = true
          · simp only [hskip, ite_true] at hrun
            simp only [Bool.and_eq_true, beq_iff_eq] at hskip
            exact shuffleFill_spec as bs mask ud keep hkeep1 hkeep2 (i + 1) out res hsz
              (fun j hj hjm => by
                by_cases hji : j < i
                · exact hpre j hji hjm
                · have e : j = i := by omega
                  subst e
                  refine ⟨(fun k' hk' => by rw [hm] at hk'; cases hk'; omega), ?_⟩
                  have h1 := (hbase j (Nat.le_refl _) hjm).2.1 hskip.1
                  have hidx : k - as.size = j := by omega
                  have hb : j < bs.size := by have := hkeep1 hskip.1; omega
                  simp [hm, hka, hidx, h1, getElem!_pos, hb])
              (fun j hj hjm => hbase j (by omega) hjm) hrun
          · simp only [hskip, Bool.false_eq_true, ite_false] at hrun
            exact shuffleFill_spec as bs mask ud keep hkeep1 hkeep2 (i + 1) (out.set! i bs[k - as.size]!) res
              (by simp [hsz])
              (fun j hj hjm => by
                by_cases e : i = j
                · subst e
                  rw [getElem_set!_self]
                  exact ⟨(fun k' hk' => by rw [hm] at hk'; cases hk'; omega), by simp [hm, hka]⟩
                · rw [getElem_set!_ne _ _ _ _ _ e]
                  exact hpre j (by omega) hjm)
              (fun j hj hjm => by
                have e : i ≠ j := by omega
                rw [getElem_set!_ne _ _ _ _ _ e]
                exact hbase j (by omega) hjm) hrun
        · simp [hkb] at hrun
    | none =>
      simp only [hm] at hrun
      exact shuffleFill_spec as bs mask ud keep hkeep1 hkeep2 (i + 1)
        (if keep != 0 then out.set! i ud else out) res
        (by split <;> simp [hsz])
        (fun j hj hjm => by
          by_cases e : i = j
          · subst e
            refine ⟨(fun k' hk' => by rw [hm] at hk'; cases hk'), ?_⟩
            split
            · rw [getElem_set!_self]; simp [hm]
            · next hk0 =>
              have hk0' : keep = 0 := by simpa using hk0
              simp only [hm]
              exact (hbase i (Nat.le_refl _) hjm).1 hk0'
          · split
            · rw [getElem_set!_ne _ _ _ _ _ e]
              exact hpre j (by omega) hjm
            · exact hpre j (by omega) hjm)
        (fun j hj hjm => by
          have e : i ≠ j := by omega
          split
          · rw [getElem_set!_ne _ _ _ _ _ e]
            exact hbase j (by omega) hjm
          · exact hbase j (by omega) hjm) hrun
  · next hi =>
    simp only [Option.some.injEq] at hrun
    subst hrun
    exact ⟨hsz, fun j hj => hpre j (by omega) hj⟩
termination_by mask.size - i

private theorem shuffleShFill_spec (a b u : Shd) (n : Nat) (mask : Array (Option Nat))
    (keep : Nat) (hkeep2 : keep = 2 → mask.size = n) (i : Nat) (out res : Array Shd)
    (hsz : out.size = mask.size)
    (hpre : ∀ (j : Nat) (_hj : j < i) (hm : j < mask.size),
      out[j]'(by omega) = match mask[j] with
        | some k => if k < n then a.get k else b.get (k - n)
        | none => u)
    (hbase : ∀ (j : Nat) (_hj : i ≤ j) (hm : j < mask.size),
      (keep = 0 → out[j]'(by omega) = u) ∧
      (keep = 1 → out[j]'(by omega) = b.get j) ∧
      (keep = 2 → out[j]'(by omega) = a.get j))
    (hrun : shuffleShFill a b u n mask keep i out = res) :
    ∃ hres : res.size = mask.size,
      ∀ (j : Nat) (hj : j < mask.size),
        res[j]'(by omega) = match mask[j] with
          | some k => if k < n then a.get k else b.get (k - n)
          | none => u := by
  unfold shuffleShFill at hrun
  split at hrun
  · next hi =>
    cases hm : mask[i] with
    | some k =>
      simp only [hm] at hrun
      by_cases hskip : ((keep == 1 && k == n + i) || (keep == 2 && k == i)) = true
      · simp only [hskip, ite_true] at hrun
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hskip
        exact shuffleShFill_spec a b u n mask keep hkeep2 (i + 1) out res hsz
          (fun j hj hjm => by
            by_cases hji : j < i
            · exact hpre j hji hjm
            · have e : j = i := by omega
              subst e
              rcases hskip with ⟨hk1, hk⟩ | ⟨hk2, hk⟩
              · have hb := (hbase j (Nat.le_refl _) hjm).2.1 hk1
                have hnot : ¬ k < n := by omega
                have hsub : k - n = j := by omega
                simp [hm, hnot, hsub, hb]
              · have ha := (hbase j (Nat.le_refl _) hjm).2.2 hk2
                have hlt : j < n := by have := hkeep2 hk2; omega
                simp [hm, hk, hlt, ha])
          (fun j hj hjm => hbase j (by omega) hjm) hrun
      · simp only [hskip, Bool.false_eq_true, ite_false] at hrun
        exact shuffleShFill_spec a b u n mask keep hkeep2 (i + 1)
          (out.set! i (if k < n then a.get k else b.get (k - n))) res (by simp [hsz])
          (fun j hj hjm => by
            by_cases e : i = j
            · subst e; rw [getElem_set!_self]; simp [hm]
            · rw [getElem_set!_ne _ _ _ _ _ e]; exact hpre j (by omega) hjm)
          (fun j hj hjm => by
            have e : i ≠ j := by omega
            rw [getElem_set!_ne _ _ _ _ _ e]; exact hbase j (by omega) hjm) hrun
    | none =>
      simp only [hm] at hrun
      exact shuffleShFill_spec a b u n mask keep hkeep2 (i + 1)
        (if keep != 0 then out.set! i u else out) res (by split <;> simp [hsz])
        (fun j hj hjm => by
          by_cases e : i = j
          · subst e
            split
            · rw [getElem_set!_self]; simp [hm]
            · next hk0 =>
              have hk0' : keep = 0 := by simpa using hk0
              simp only [hm]
              exact (hbase i (Nat.le_refl _) hjm).1 hk0'
          · split
            · rw [getElem_set!_ne _ _ _ _ _ e]; exact hpre j (by omega) hjm
            · exact hpre j (by omega) hjm)
        (fun j hj hjm => by
          have e : i ≠ j := by omega
          split
          · rw [getElem_set!_ne _ _ _ _ _ e]; exact hbase j (by omega) hjm
          · exact hbase j (by omega) hjm) hrun
  · next hi =>
    subst hrun
    exact ⟨hsz, fun j hj => hpre j (by omega) hj⟩
termination_by mask.size - i

private theorem foldl_set_size {α : Type} (xs : List (Nat × Option Nat)) (f : Option Nat → α)
    (base : Array α) :
    (xs.foldl (fun out (i, m) => out.set! i (f m)) base).size = base.size := by
  induction xs generalizing base with
  | nil => rfl
  | cons p xs ih => simp only [List.foldl_cons, ih, Array.size_set!]

private theorem foldl_set_getElem {α : Type} (xs : List (Nat × Option Nat)) (f : Option Nat → α)
    (base : Array α) {j : Nat} (hj : j < base.size)
    (hnodup : (xs.map Prod.fst).Nodup) :
    (xs.foldl (fun out (i, m) => out.set! i (f m)) base)[j]'(by rw [foldl_set_size]; exact hj) =
      match xs.find? (·.1 == j) with
      | some (_, m) => f m
      | none => base[j] := by
  induction xs generalizing base with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i, m⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hni, hnd⟩ := hnodup
    simp only [List.foldl_cons, List.find?_cons]
    have h1 := ih (base.set! i (f m)) (by simp [hj]) hnd
    rw [h1]
    by_cases e : i = j
    · subst e
      have hnone : xs.find? (·.1 == i) = none := by
        cases hf : xs.find? (·.1 == i) with
        | none => rfl
        | some q =>
          have hmem := List.mem_of_find?_eq_some hf
          have hpred := List.find?_some hf
          simp only [beq_iff_eq] at hpred
          exact absurd (List.mem_map.2 ⟨q, hmem, hpred⟩) hni
      simp [hnone, Array.set!_eq_setIfInBounds]
    · have hbe : (i == j) = false := beq_false_of_ne e
      simp only [hbe]
      rw [getElem_set!_ne base i j (f m) _ e]

private theorem zipIdx_filterMap_spec (mask : Array (Option Nat)) (n1 n2 : Nat) :
    let sh := Shuf.make mask n1 n2
    (sh.sets.toList.map Prod.fst).Nodup ∧
    ∀ (j : Nat) (hj : j < mask.size),
      sh.sets.toList.find? (·.1 == j) =
        match mask[j] with
        | some k => if (sh.keep == 1 && k == n1 + j) || (sh.keep == 2 && k == j) then none else some (j, some k)
        | none => if sh.keep == 0 then none else some (j, none) := by
  intro sh
  let keep := Shuf.keepOf mask n1 n2
  let pred : Option Nat × Nat → Option (Nat × Option Nat) := fun (m, i) => match m with
    | some k => if (keep == 1 && k == n1 + i) || (keep == 2 && k == i) then none else some (i, m)
    | none => if keep == 0 then none else some (i, m)
  have hsets : sh.sets.toList = (mask.toList.zipIdx).filterMap pred := by
    simp only [sh, Shuf.make, Array.toList_filterMap, Array.toList_zipIdx]
    rfl
  rw [hsets]
  suffices ∀ (l : List (Option Nat)) (off : Nat),
      (((l.zipIdx off).filterMap pred).map Prod.fst).Nodup ∧
      (∀ p ∈ (l.zipIdx off).filterMap pred, off ≤ p.1 ∧ p.1 < off + l.length) ∧
      ∀ (j : Nat) (hj : j < l.length),
        ((l.zipIdx off).filterMap pred).find? (·.1 == off + j) = pred (l[j], off + j) by
    have h0 := this mask.toList 0
    refine ⟨h0.1, fun j hj => ?_⟩
    have h1 := h0.2.2 j (by simpa using hj)
    simp only [Nat.zero_add, Array.getElem_toList] at h1
    rw [h1]
    dsimp only [pred, sh, Shuf.make, keep]
    cases mask[j] <;> rfl
  intro l
  induction l with
  | nil => intro off; exact ⟨List.nodup_nil, fun _ hm => by simp at hm, fun _ hj => by simp at hj⟩
  | cons a l ih =>
    intro off
    obtain ⟨hnd, hbd, hfind⟩ := ih (off + 1)
    simp only [List.zipIdx_cons, List.filterMap_cons]
    have hpred_fst : ∀ q, pred (a, off) = some q → q.1 = off := by
      intro q hq
      cases a with
      | none =>
        dsimp only [pred] at hq
        split at hq <;> cases hq; rfl
      | some k =>
        dsimp only [pred] at hq
        split at hq <;> cases hq; rfl
    cases hp : pred (a, off) with
    | none =>
      refine ⟨hnd, fun p hm => by have := hbd p hm; simp only [List.length_cons]; omega, fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [hp]
        cases hf : ((l.zipIdx (off + 1)).filterMap pred).find? (·.1 == off) with
        | none => rfl
        | some q =>
          have h1 := hbd q (List.mem_of_find?_eq_some hf)
          have h2 : q.1 = off := by simpa using List.find?_some hf
          omega
      | succ j =>
        have e : off + (j + 1) = off + 1 + j := by omega
        rw [e]; simpa using hfind j (by simp at hj; omega)
    | some q =>
      have hq1 := hpred_fst q hp
      have hnotmem : q.1 ∉ (((l.zipIdx (off + 1)).filterMap pred).map Prod.fst) := by
        intro hm
        obtain ⟨p, hp', he⟩ := List.mem_map.1 hm
        have := hbd p hp'; omega
      refine ⟨List.nodup_cons.2 ⟨hnotmem, hnd⟩, fun p hm => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · simp [hq1]
        · have := hbd p hm; simp only [List.length_cons]; omega
      · cases j with
        | zero => simp [hq1, hp]
        | succ j =>
          have hne : (q.1 == off + (j + 1)) = false := beq_false_of_ne (by omega)
          have e : off + (j + 1) = off + 1 + j := by omega
          simp only [List.find?_cons, hne, List.getElem_cons_succ]
          rw [e]; exact hfind j (by simp at hj; omega)

private theorem shuffleValGen_spec {as bs : Array Val} {mask : Array (Option Nat)} {ud : Val}
    {res : Array Val} (h : shuffleValGen as bs mask ud = some (.vec res)) :
    ∃ hres : res.size = mask.size,
      ∀ (j : Nat) (hj : j < mask.size),
        (∀ k, mask[j] = some k → k < as.size + bs.size) ∧
        res[j]'(by omega) = match mask[j] with
          | some k => if k < as.size then as[k]! else bs[k - as.size]!
          | none => ud := by
  unfold shuffleValGen at h
  simp only [Option.map_eq_some_iff, Val.vec.injEq] at h
  obtain ⟨r, hr, rfl⟩ := h
  split at hr
  · next hc1 =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
    exact shuffleFill_spec as bs mask ud 1 (fun _ => hc1.1.2) (fun h => by cases h) 0 bs r
      hc1.1.2.symm (fun _ hj _ => nomatch hj)
      (fun j _ hj => ⟨(fun h => nomatch h), (fun _ => rfl), (fun h => nomatch h)⟩) hr
  · split at hr
    · next hc2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      exact shuffleFill_spec as bs mask ud 2 (fun h => by cases h) (fun _ => hc2.1.2) 0 as r
        hc2.1.2.symm (fun _ hj _ => nomatch hj)
        (fun j _ hj => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun _ => rfl)⟩) hr
    · exact shuffleFill_spec as bs mask ud 0 (fun h => by cases h) (fun h => by cases h) 0
        (Array.replicate mask.size ud) r (by simp) (fun _ hj _ => nomatch hj)
        (fun j _ hj => ⟨(fun _ => by simp), (fun h => nomatch h), (fun h => nomatch h)⟩) hr

private theorem shuffleVal_spec {as bs : Array Val} {mask : Array (Option Nat)} {n1 n2 : Nat}
    {ud : Val} {res : Array Val}
    (h : shuffleVal as bs (Shuf.make mask n1 n2) ud = some (.vec res)) :
    ∃ hres : res.size = mask.size,
      ∀ (j : Nat) (hj : j < mask.size),
        (∀ k, mask[j] = some k → k < as.size + bs.size) ∧
        res[j]'(by omega) = match mask[j] with
          | some k => if k < as.size then as[k]! else bs[k - as.size]!
          | none => ud := by
  unfold shuffleVal at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hin, hn1⟩, hn2⟩ := hc
    simp only [Shuf.make] at hn1 hn2 hin
    simp only [Option.some.injEq, Val.vec.injEq] at h
    subst h
    obtain ⟨hnd, hfind⟩ := zipIdx_filterMap_spec mask n1 n2
    have hkeep1_sz : (Shuf.make mask n1 n2).keep = 1 → mask.size = n2 := by
      intro h1; dsimp only [Shuf.make, Shuf.keepOf] at h1
      split at h1
      · next hc1 => simp only [Bool.and_eq_true, beq_iff_eq] at hc1; exact hc1.1.2
      · split at h1 <;> cases h1
    have hkeep2_sz : (Shuf.make mask n1 n2).keep = 2 → mask.size = n1 := by
      intro h2; dsimp only [Shuf.make, Shuf.keepOf] at h2
      split at h2
      · cases h2
      · split at h2
        · next hc2 => simp only [Bool.and_eq_true, beq_iff_eq] at hc2; exact hc2.1.2
        · cases h2
    let base : Array Val :=
      if (Shuf.make mask n1 n2).keep == 1 then bs
      else if (Shuf.make mask n1 n2).keep == 2 then as
      else Array.replicate (Shuf.make mask n1 n2).mask.size ud
    have hbase_sz : base.size = mask.size := by
      dsimp only [base]
      split
      · next h1 => simp only [beq_iff_eq] at h1; have := hkeep1_sz h1; omega
      · split
        · next h2 => simp only [beq_iff_eq] at h2; have := hkeep2_sz h2; omega
        · simp [Shuf.make]
    let fn : Option Nat → Val := fun m => match m with
      | some k => if k < (Shuf.make mask n1 n2).n1 then as[k]! else bs[k - (Shuf.make mask n1 n2).n1]!
      | none => ud
    rw [← Array.foldl_toList]
    have hsz : ((Shuf.make mask n1 n2).sets.toList.foldl (fun out (i, m) => out.set! i (fn m)) base).size = mask.size := by
      rw [foldl_set_size]; exact hbase_sz
    refine ⟨hsz, fun j hj => ?_⟩
    have hlt_k : ∀ k, mask[j] = some k → k < as.size + bs.size := by
      intro k hk
      rw [Array.all_eq_true] at hin
      have := hin j hj
      rw [hk] at this
      simp only [decide_eq_true_eq] at this; omega
    refine ⟨hlt_k, ?_⟩
    have hget := foldl_set_getElem (Shuf.make mask n1 n2).sets.toList fn base (hbase_sz.symm ▸ hj) hnd
    change ((Shuf.make mask n1 n2).sets.toList.foldl (fun out (i, m) => out.set! i (fn m)) base)[j]'(by omega) = _
    rw [hget, hfind j hj]
    have hn1' : (Shuf.make mask n1 n2).n1 = as.size := hn1.symm
    cases hm : mask[j] with
    | some k =>
      by_cases hskip : (((Shuf.make mask n1 n2).keep == 1 && k == n1 + j) ||
          ((Shuf.make mask n1 n2).keep == 2 && k == j)) = true
      · simp only [hskip, ite_true]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hskip
        rcases hskip with ⟨hk1, hkj⟩ | ⟨hk2, hkj⟩
        · have hnot : ¬ k < as.size := by omega
          have hsub : k - as.size = j := by omega
          have hjb : j < bs.size := by have := hkeep1_sz hk1; omega
          simp [base, hk1, hnot, hsub, getElem!_pos, hjb]
        · have hlt : j < as.size := by have := hkeep2_sz hk2; omega
          subst hkj
          simp [base, hk2, hlt, getElem!_pos]
      · simp only [hskip, Bool.false_eq_true, ite_false, fn, hn1']
    | none =>
      by_cases hk0 : ((Shuf.make mask n1 n2).keep == 0) = true
      · simp only [hk0, ite_true]
        simp only [beq_iff_eq] at hk0
        simp [base, hk0]
      · simp only [hk0, Bool.false_eq_true, ite_false, fn]
  · exact shuffleValGen_spec h

private theorem shuffleShGen_getElem (line : Nat) (a b : Shd) (n : Nat) (mask : Array (Option Nat))
    {zs : Array Shd} (hs : shuffleShGen line a b n mask = .many zs) :
    ∃ hzs : zs.size = mask.size,
      ∀ (j : Nat) (hj : j < mask.size),
        zs[j]'(by omega) = match mask[j] with
          | some k => if k < n then a.get k else b.get (k - n)
          | none => .one { bad := some { kind := .undef, line } } := by
  unfold shuffleShGen at hs
  dsimp only at hs
  split at hs
  · cases hs
  · simp only [Shd.many.injEq] at hs
    let u : Shd := .one { bad := some { kind := .undef, line } }
    cases a with
    | one sa =>
      cases b with
      | one sb =>
        exact shuffleShFill_spec (.one sa) (.one sb) u n mask 0 (fun h => nomatch h) 0
          (Array.replicate mask.size u) zs (by simp) (fun _ hj _ => nomatch hj)
          (fun _ _ _ => ⟨(fun _ => by simp), (fun h => nomatch h), (fun h => nomatch h)⟩) hs
      | many ys =>
        dsimp only at hs
        split at hs
        · next hc1 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc1
          exact shuffleShFill_spec (.one sa) (.many ys) u n mask 1 (fun h => nomatch h) 0 ys zs
            hc1.1.2.symm (fun _ hj _ => nomatch hj)
            (fun j _ hj => ⟨(fun h => nomatch h),
              (fun _ => by simp [Shd.get, Array.getElem?_eq_getElem (by omega : j < ys.size)]),
              (fun h => nomatch h)⟩) hs
        · exact shuffleShFill_spec (.one sa) (.many ys) u n mask 0 (fun h => nomatch h) 0
            (Array.replicate mask.size u) zs (by simp) (fun _ hj _ => nomatch hj)
            (fun _ _ _ => ⟨(fun _ => by simp), (fun h => nomatch h), (fun h => nomatch h)⟩) hs
    | many xs =>
      cases b with
      | many ys =>
        dsimp only at hs
        split at hs
        · next hc1 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc1
          exact shuffleShFill_spec (.many xs) (.many ys) u n mask 1 (fun h => nomatch h) 0 ys zs
            hc1.1.2.symm (fun _ hj _ => nomatch hj)
            (fun j _ hj => ⟨(fun h => nomatch h),
              (fun _ => by simp [Shd.get, Array.getElem?_eq_getElem (by omega : j < ys.size)]),
              (fun h => nomatch h)⟩) hs
        · exact shuffleShFill_spec (.many xs) (.many ys) u n mask 0 (fun h => nomatch h) 0
            (Array.replicate mask.size u) zs (by simp) (fun _ hj _ => nomatch hj)
            (fun _ _ _ => ⟨(fun _ => by simp), (fun h => nomatch h), (fun h => nomatch h)⟩) hs
      | one sb =>
        dsimp only at hs
        split at hs
        · next hc2 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc2
          exact shuffleShFill_spec (.many xs) (.one sb) u n mask 2 (fun _ => hc2.1.1.2) 0 xs zs
            hc2.1.2.symm (fun _ hj _ => nomatch hj)
            (fun j _ hj => ⟨(fun h => nomatch h), (fun h => nomatch h),
              (fun _ => by simp [Shd.get, Array.getElem?_eq_getElem (by omega : j < xs.size)])⟩) hs
        · exact shuffleShFill_spec (.many xs) (.one sb) u n mask 0 (fun h => nomatch h) 0
            (Array.replicate mask.size u) zs (by simp) (fun _ hj _ => nomatch hj)
            (fun _ _ _ => ⟨(fun _ => by simp), (fun h => nomatch h), (fun h => nomatch h)⟩) hs

/-- Relational soundness of `shuffleSh` matching `Eval.shuffleVal` for a prepared `Shuf.make`
mask. -/
theorem shuffleSh_agree {line n1 n2 : Nat} {a b : Shd} {as1 as2 bs1 bs2 res1 res2 : Array Val}
    {mask : Array (Option Nat)} {ud : Val}
    (ha : ShdAgree a (.vec as1) (.vec as2)) (hb : ShdAgree b (.vec bs1) (.vec bs2))
    (has : as1.size = as2.size) (hbs : bs1.size = bs2.size)
    (h1 : shuffleVal as1 bs1 (Shuf.make mask n1 n2) ud = some (.vec res1))
    (h2 : shuffleVal as2 bs2 (Shuf.make mask n1 n2) ud = some (.vec res2)) :
    ShdAgree (shuffleSh line a b as1.size (Shuf.make mask n1 n2)) (.vec res1) (.vec res2) := by
  obtain ⟨hr1_sz, hr1_get⟩ := shuffleVal_spec h1
  obtain ⟨hr2_sz, hr2_get⟩ := shuffleVal_spec h2
  have hlane_agree : ∀ (j : Nat) (hj : j < mask.size),
      ShdAgree (match mask[j] with
        | some k => if k < as1.size then a.get k else b.get (k - as1.size)
        | none => .one { bad := some { kind := .undef, line } })
        (res1[j]'(by omega)) (res2[j]'(by omega)) := by
    intro j hj
    obtain ⟨hk1, he1⟩ := hr1_get j hj
    obtain ⟨_, he2⟩ := hr2_get j hj
    rw [he1, he2]
    cases hm : mask[j] with
    | none => exact .one fun hbe => by simp [Sh.bitsExact, Kind.varies] at hbe
    | some k =>
      have hk := hk1 k hm
      by_cases hka : k < as1.size
      · have hka2 : k < as2.size := by omega
        simp only [hka, hka2, ite_true, getElem!_pos]
        exact shdAgree_get_vec ha hka hka2
      · have hka2 : ¬ k < as2.size := by omega
        have hkb1 : k - as1.size < bs1.size := by omega
        have hkb2 : k - as1.size < bs2.size := by omega
        have hkb2' : k - as2.size < bs2.size := by omega
        simp only [hka, hka2, ite_false]
        rw [getElem!_pos bs1 (k - as1.size) hkb1, getElem!_pos bs2 (k - as2.size) hkb2']
        simpa [has] using shdAgree_get_vec hb hkb1 hkb2
  unfold shuffleSh
  dsimp only
  split
  · next hall =>
    refine .one fun _ => ?_
    congr 1
    refine Array.ext (by omega) fun j h1j h2j => ?_
    have hjm : j < mask.size := by omega
    rw [Array.all_eq_true] at hall
    have hlc := hall j hjm
    cases hm : mask[j] with
    | none => simp [Shuf.make, hm] at hlc
    | some k =>
      have hla := hlane_agree j hjm
      simp only [Shuf.make, hm] at hlc hla
      by_cases hka : k < as1.size
      · simp only [hka, ite_true] at hlc hla
        rw [Bool.or_eq_true] at hlc
        rcases hlc with hca | hga
        · have heq := shdAgree_eq_of_allBitsExact ha (shd_clean_bitsExact hca)
          injection heq with hes
          obtain ⟨_, he1⟩ := hr1_get j hjm
          obtain ⟨_, he2⟩ := hr2_get j hjm
          rw [he1, he2]; simp only [hm, hes, ← has, hka, ite_true]
        · exact shdAgree_eq_of_allBitsExact hla (shd_clean_bitsExact hga)
      · simp only [hka, ite_false] at hlc hla
        rw [Bool.or_eq_true] at hlc
        rcases hlc with hcb | hgb
        · have heq := shdAgree_eq_of_allBitsExact hb (shd_clean_bitsExact hcb)
          injection heq with hes
          obtain ⟨_, he1⟩ := hr1_get j hjm
          obtain ⟨_, he2⟩ := hr2_get j hjm
          rw [he1, he2]; simp only [hm, hes, ← has, hka, ite_false]
        · exact shdAgree_eq_of_allBitsExact hla (shd_clean_bitsExact hgb)
  · next hnot =>
    split
    · next base hbase =>
      have hbase_props : ∃ hbase_sz : base.size = mask.size,
          ∀ (j : Nat) (hj : j < mask.size),
            ((Shuf.make mask n1 n2).keep = 0 → base[j]'(by omega) = .one { bad := some { kind := .undef, line } }) ∧
            ((Shuf.make mask n1 n2).keep = 1 → base[j]'(by omega) = b.get j) ∧
            ((Shuf.make mask n1 n2).keep = 2 → base[j]'(by omega) = a.get j) := by
        split at hbase
        · cases hbase
        · split at hbase
          · next hk1 =>
            simp only [beq_iff_eq] at hk1
            cases b with
            | many ys =>
              dsimp only at hbase
              split at hbase
              · next hy =>
                simp only [beq_iff_eq, Shuf.make] at hy
                injection hbase with hb'; subst hb'
                exact ⟨hy, fun j hj => ⟨fun h => by omega,
                  fun _ => by simp [Shd.get, Array.getElem?_eq_getElem (by omega : j < ys.size)],
                  fun h => by omega⟩⟩
              · cases hbase
            | one sb =>
              dsimp only at hbase
              injection hbase with hb'; subst hb'
              exact ⟨by simp [Shuf.make], fun j hj => ⟨fun h => by omega, fun _ => by simp [Shd.get], fun h => by omega⟩⟩
          · split at hbase
            · next hk2 =>
              simp only [beq_iff_eq] at hk2
              cases a with
              | many xs =>
                dsimp only at hbase
                split at hbase
                · next hx =>
                  simp only [beq_iff_eq, Shuf.make] at hx
                  injection hbase with hb'; subst hb'
                  exact ⟨hx, fun j hj => ⟨fun h => by omega, fun h => by omega,
                    fun _ => by simp [Shd.get, Array.getElem?_eq_getElem (by omega : j < xs.size)]⟩⟩
                · cases hbase
              | one sa =>
                dsimp only at hbase
                injection hbase with hb'; subst hb'
                exact ⟨by simp [Shuf.make], fun j hj => ⟨fun h => by omega, fun h => by omega, fun _ => by simp [Shd.get]⟩⟩
            · next hk1 hk2 =>
              injection hbase with hb'; subst hb'
              exact ⟨by simp [Shuf.make], fun j hj => ⟨fun _ => by simp,
                fun h => absurd (beq_iff_eq.2 h) hk1, fun h => absurd (beq_iff_eq.2 h) hk2⟩⟩
      obtain ⟨hbase_sz, hbase_get⟩ := hbase_props
      have hn1_eq : as1.size = n1 := by
        split at hbase
        · cases hbase
        · next hcond =>
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
            beq_iff_eq, Shuf.make] at hcond
          exact hcond.2
      obtain ⟨hnd, hfind⟩ := zipIdx_filterMap_spec mask n1 n2
      let fn : Option Nat → Shd := fun m => match m with
        | some j => if j < as1.size then a.get j else b.get (j - as1.size)
        | none => .one { bad := some { kind := .undef, line } }
      rw [← Array.foldl_toList]
      change ShdAgree (.many ((Shuf.make mask n1 n2).sets.toList.foldl (fun out (i, m) => out.set! i (fn m)) base)) _ _
      have hsz : ((Shuf.make mask n1 n2).sets.toList.foldl (fun out (i, m) => out.set! i (fn m)) base).size = mask.size := by
        rw [foldl_set_size]; exact hbase_sz
      refine .vec (by omega) (by omega) fun j hj => ?_
      have hjm : j < mask.size := by omega
      have hget := foldl_set_getElem (Shuf.make mask n1 n2).sets.toList fn base (j := j) (hbase_sz.symm ▸ hjm) hnd
      rw [hget, hfind j hjm]
      have hla := hlane_agree j hjm
      cases hm : mask[j] with
      | none =>
        simp only [hm] at hla ⊢
        by_cases hk0 : ((Shuf.make mask n1 n2).keep == 0) = true
        · simp only [hk0, ite_true]
          simp only [beq_iff_eq] at hk0
          rw [(hbase_get j hjm).1 hk0]; exact hla
        · simp only [hk0, Bool.false_eq_true, ite_false, fn]; exact hla
      | some k =>
        simp only [hm] at hla ⊢
        by_cases hskip : (((Shuf.make mask n1 n2).keep == 1 && k == n1 + j) ||
            ((Shuf.make mask n1 n2).keep == 2 && k == j)) = true
        · simp only [hskip, ite_true]
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hskip
          rcases hskip with ⟨hk1, hkj⟩ | ⟨hk2, hkj⟩
          · rw [(hbase_get j hjm).2.1 hk1]
            have hnot : ¬ k < as1.size := by omega
            have hsub : k - as1.size = j := by omega
            simpa [hnot, hsub] using hla
          · rw [(hbase_get j hjm).2.2 hk2]
            have hlt : k < as1.size := by
              have hk : (Shuf.make mask n1 n2).keep = Shuf.keepOf mask n1 n2 := rfl
              rw [hk] at hk2; unfold Shuf.keepOf at hk2; dsimp only at hk2
              split at hk2
              · cases hk2
              · split at hk2
                · next h2 => simp only [Bool.and_eq_true, beq_iff_eq] at h2; omega
                · cases hk2
            subst hkj
            simpa [hlt] using hla
        · simp only [hskip, Bool.false_eq_true, ite_false, fn]; exact hla
    · next hbase =>
      cases hgen : shuffleShGen line a b as1.size (Shuf.make mask n1 n2).mask with
      | one x =>
        unfold shuffleShGen at hgen
        dsimp only at hgen
        simp [hnot] at hgen
      | many zs =>
        obtain ⟨hzs, hzg⟩ := shuffleShGen_getElem line a b as1.size mask (by simpa [Shuf.make] using hgen)
        refine .vec (by omega) (by omega) fun j hj => ?_
        rw [hzg j (by omega)]
        exact hlane_agree j (by omega)

/-! ## Aggregate shadows (`extractValueSh`, `insertValueSh`) -/

/-- Relational soundness of `extractValueSh` matching `Eval.extractVal`. -/
theorem extractValueSh_agree : ∀ {idx : List Nat} {agg : Shd} {v1 v2 r1 r2 : Val},
    ShdAgree agg v1 v2 →
    extractVal v1 idx = .ok r1 → extractVal v2 idx = .ok r2 →
    ShdAgree (extractValueSh agg idx) r1 r2
  | [], _, _, _, _, _, h, h1, h2 => by
    simp only [extractVal, pure, Except.pure, Except.ok.injEq] at h1 h2
    subst h1; subst h2; exact h
  | i :: is, agg, .agg es1, .agg es2, r1, r2, h, h1, h2 => by
    simp only [extractVal] at h1 h2
    split at h1
    · next hi1 =>
      split at h2
      · next hi2 =>
        simp only [extractValueSh]
        exact extractValueSh_agree (shdAgree_get_agg h hi1 hi2) h1 h2
      · cases h2
    · cases h1
  | _ :: _, _, .int .., _, _, _, _, h1, _ | _ :: _, _, .flt .., _, _, _, _, h1, _
  | _ :: _, _, .ptr .., _, _, _, _, h1, _ | _ :: _, _, .poison .., _, _, _, _, h1, _
  | _ :: _, _, .undef .., _, _, _, _, h1, _ | _ :: _, _, .vec .., _, _, _, _, h1, _ => by
    simp [extractVal] at h1
  | _ :: _, _, .agg _, .int .., _, _, _, _, h2 | _ :: _, _, .agg _, .flt .., _, _, _, _, h2
  | _ :: _, _, .agg _, .ptr .., _, _, _, _, h2 | _ :: _, _, .agg _, .poison .., _, _, _, _, h2
  | _ :: _, _, .agg _, .undef .., _, _, _, _, h2 | _ :: _, _, .agg _, .vec .., _, _, _, _, h2 => by
    simp [extractVal] at h2

/-- When `insertValueSh` expands a uniform shadow `.one _` into an array of length `n`, the
corresponding aggregate value has size `n` (automatically true for single-index `idx = [i]` when
`n` is the aggregate's size). -/
def InsertSizes : Shd → Val → Nat → List Nat → Prop
  | _, _, _, [] => True
  | .many xs, .agg es, n, i :: is =>
      ∀ (hi : i < xs.size) (he : i < es.size), InsertSizes xs[i] es[i] n is
  | .one s, .agg es, n, i :: is =>
      es.size = n ∧ ∀ (he : i < es.size), InsertSizes (.one s) es[i] n is
  | _, _, _, _ :: _ => True

/-- Relational soundness of `insertValueSh` matching `Eval.insertVal`. -/
theorem insertValueSh_agree : ∀ {idx : List Nat} {agg elt : Shd} {n : Nat} {v1 v2 e1 e2 r1 r2 : Val},
    ShdAgree agg v1 v2 → ShdAgree elt e1 e2 →
    InsertSizes agg v1 n idx →
    SameShape v1 v2 →
    insertVal v1 idx e1 = .ok r1 → insertVal v2 idx e2 = .ok r2 →
    ShdAgree (insertValueSh agg elt n idx) r1 r2
  | [], _, _, _, _, _, _, _, _, _, _, he, _, _, h1, h2 => by
    simp only [insertVal, pure, Except.pure, Except.ok.injEq] at h1 h2
    subst h1; subst h2; exact he
  | i :: is, agg, elt, n, .agg es1, .agg es2, e1, e2, r1, r2, ha, he, hsz, hss, h1, h2 => by
    simp only [insertVal] at h1 h2
    split at h1
    · next hi1 =>
      split at h2
      · next hi2 =>
        cases hx1 : insertVal es1[i] is e1 with
        | error err => simp [hx1, Functor.map, Except.map] at h1
        | ok x1 =>
          cases hx2 : insertVal es2[i] is e2 with
          | error err => simp [hx2, Functor.map, Except.map] at h2
          | ok x2 =>
            simp only [hx1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h1
            simp only [hx2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h2
            subst h1; subst h2
            cases hss with
            | scalar hv _ => simp [isScalarVal] at hv
            | agg hes_sz hes_ss =>
              have hinner_agree := shdAgree_get_agg ha hi1 hi2
              cases ha with
              | @agg xs _ _ hxs _ hxl =>
                have hix : i < xs.size := by omega
                have hinner : ShdAgree (insertValueSh xs[i] elt n is) x1 x2 :=
                  insertValueSh_agree (hxl i hix) he (hsz hix hi1) (hes_ss i hi1) hx1 hx2
                simp only [insertValueSh]
                refine .agg (by simp [hxs]) (by simp [hes_sz]) fun j hj => ?_
                simp only [Array.size_modify] at hj
                by_cases hji : j = i
                · subst hji
                  simp only [Array.getElem_modify_self, Array.getElem_set_self]
                  exact hinner
                · have hne : i ≠ j := Ne.symm hji
                  simp only [Array.getElem_modify_of_ne hne, Array.getElem_set, ite_eq_right hne]
                  exact hxl j hj
              | one hagg =>
                obtain ⟨hn_eq, hsz_in⟩ := hsz
                have hinner : ShdAgree (insertValueSh (.one _) elt n is) x1 x2 :=
                  insertValueSh_agree hinner_agree he (hsz_in hi1) (hes_ss i hi1) hx1 hx2
                simp only [insertValueSh]
                refine .agg (by simp [hn_eq]) (by simp [hes_sz]) fun j hj => ?_
                simp only [Array.size_modify, Array.size_replicate] at hj
                by_cases hji : j = i
                · subst hji
                  simp only [Array.getElem_modify_self, Array.getElem_replicate, Array.getElem_set_self]
                  exact hinner
                · have hne : i ≠ j := Ne.symm hji
                  simp only [Array.getElem_modify_of_ne hne, Array.getElem_replicate,
                    Array.getElem_set, ite_eq_right hne]
                  exact shdAgree_get_agg (.one hagg) (by omega : j < es1.size) (by omega : j < es2.size)
      · cases h2
    · cases h1
  | _ :: _, _, _, _, .int .., _, _, _, _, _, _, _, _, _, h1, _
  | _ :: _, _, _, _, .flt .., _, _, _, _, _, _, _, _, _, h1, _
  | _ :: _, _, _, _, .ptr .., _, _, _, _, _, _, _, _, _, h1, _
  | _ :: _, _, _, _, .poison .., _, _, _, _, _, _, _, _, _, h1, _
  | _ :: _, _, _, _, .undef .., _, _, _, _, _, _, _, _, _, h1, _
  | _ :: _, _, _, _, .vec .., _, _, _, _, _, _, _, _, _, h1, _ => by
    simp [insertVal] at h1
  | _ :: _, _, _, _, .agg _, .int .., _, _, _, _, _, _, _, _, _, h2
  | _ :: _, _, _, _, .agg _, .flt .., _, _, _, _, _, _, _, _, _, h2
  | _ :: _, _, _, _, .agg _, .ptr .., _, _, _, _, _, _, _, _, _, h2
  | _ :: _, _, _, _, .agg _, .poison .., _, _, _, _, _, _, _, _, _, h2
  | _ :: _, _, _, _, .agg _, .undef .., _, _, _, _, _, _, _, _, _, h2
  | _ :: _, _, _, _, .agg _, .vec .., _, _, _, _, _, _, _, _, _, h2 => by
    simp [insertVal] at h2

/-! ## Fast path `mfast` soundness -/

/-- The operands whose level codes `Monitor.fastLvl` combines. -/
def fastOpnds : POp → List Opnd
  | .ibin _ _ _ a b | .fbin _ _ _ a b | .fcmp _ _ _ a b | .icmp _ _ a b => [a, b]
  | .fneg _ _ a | .cast _ _ _ _ a _ => [a]
  | .gep _ _ base idx _ => base :: idx.toList
  | .select c _ _ _ => [c]
  | _ => []

private theorem u8_or_lt4 {a b : UInt8} (h : (a ||| b) < 4) : a < 4 ∧ b < 4 := by
  have ha : (a ||| b).toNat < 4 := h
  have key : ∀ x y : UInt8, (x ||| y).toNat < 4 → x.toNat < 4 := by
    intro x y hxy
    cases Nat.lt_or_ge x.toNat 4 with
    | inl hlt => exact hlt
    | inr hge =>
      exfalso
      rw [UInt8.toNat_or] at hxy
      have hdiv : (x.toNat ||| y.toNat) / 4 = (x.toNat / 4) ||| (y.toNat / 4) := by
        simpa [Nat.shiftRight_eq_div_pow] using @Nat.shiftRight_or_distrib 2 x.toNat y.toNat
      have hd0 : (x.toNat ||| y.toNat) / 4 = 0 := by omega
      rw [hdiv] at hd0
      have := congrArg (·.testBit (Nat.log2 (x.toNat / 4))) hd0
      simp [Nat.testBit_or, Nat.testBit_log2 (by omega : x.toNat / 4 ≠ 0)] at this
  refine ⟨key a b ha, key b a ?_⟩
  simpa [UInt8.toNat_or, Nat.or_comm] using ha

/-- Whenever `opndCode regs x < 4`, operand `x` has a scalar shadow `.one s` with `s.bad = none`
and `lvlCode s.lvl = opndCode regs x`. -/
theorem opndCode_lt4 {regs : Array Shd} {x : Opnd} (h : opndCode regs x < 4) :
    ∃ s : Sh, shOf regs x = .one s ∧ s.bad = none ∧ lvlCode s.lvl = opndCode regs x := by
  cases x with
  | reg i =>
    simp only [opndCode, shOf, Array.getD_eq_getD_getElem?] at h ⊢
    cases hg : regs[i]? with
    | none =>
      simp only [hg] at h ⊢
      exact ⟨{}, rfl, rfl, rfl⟩
    | some sd =>
      simp only [hg] at h ⊢
      cases sd with
      | one s =>
        dsimp only at h
        split at h
        · next hb =>
          exact ⟨s, rfl, Option.isNone_iff_eq_none.1 hb, by simp [hb]⟩
        · exact absurd h (by decide)
      | many _ => dsimp only at h; exact absurd h (by decide)
  | const v =>
    simp only [opndCode, shOf] at h ⊢
    cases v with
    | undef _ | poison _ => dsimp only at h; exact absurd h (by decide)
    | vec es =>
      dsimp only at h
      cases hc : constSh (.vec es) with
      | one s =>
        simp only [hc] at h
        split at h
        · next hb =>
          exact ⟨s, rfl, Option.isNone_iff_eq_none.1 hb, by simp [hb]⟩
        · exact absurd h (by decide)
      | many _ => simp only [hc] at h; exact absurd h (by decide)
    | agg es =>
      dsimp only at h
      cases hc : constSh (.agg es) with
      | one s =>
        simp only [hc] at h
        split at h
        · next hb =>
          exact ⟨s, rfl, Option.isNone_iff_eq_none.1 hb, by simp [hb]⟩
        · exact absurd h (by decide)
      | many _ => simp only [hc] at h; exact absurd h (by decide)
    | int _ _ | wide _ _ _ | flt _ _ | ptr _ _ =>
      exact ⟨{}, (by unfold constSh; rfl), rfl, rfl⟩

private theorem foldl_opndCode_lt4 (sh : Array Shd) (xs : List Opnd) (init : Lvl)
    (h : xs.foldl (fun c x => c ||| opndCode sh x) (lvlCode init) < 4) :
    (∀ x ∈ xs, ∃ s : Sh, shOf sh x = .one s ∧ s.bad = none) ∧
    xs.foldl (fun c x => c ||| opndCode sh x) (lvlCode init) =
      lvlCode (xs.foldl (fun l x => l.join (shOf sh x).summary.lvl) init) := by
  induction xs generalizing init with
  | nil => exact ⟨(fun _ hx => nomatch hx), rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons] at h ⊢
    have hlt_step : ∀ (ys : List Opnd) (c : UInt8),
        ys.foldl (fun a y => a ||| opndCode sh y) c < 4 → c < 4 := by
      intro ys
      induction ys with
      | nil => intro c hc; exact hc
      | cons y ys ihy =>
        intro c hc
        exact (u8_or_lt4 (ihy _ hc)).1
    have h0 : (lvlCode init ||| opndCode sh x) < 4 := hlt_step xs _ h
    obtain ⟨s, hsh, hbad, hcode⟩ := opndCode_lt4 (u8_or_lt4 h0).2
    have heq : lvlCode init ||| opndCode sh x = lvlCode (init.join s.lvl) := by
      rw [← hcode, lvlCode_join]
    rw [heq] at h ⊢
    obtain ⟨hall, hfold⟩ := ih (init.join s.lvl) h
    refine ⟨fun y hy => ?_, by simpa [hsh, Shd.summary] using hfold⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨s, hsh, hbad⟩
    · exact hall y hy

/-- Soundness of `Monitor.fastLvl`: whenever `fastLvl` fires (`< 4`), the path is untainted,
every fast-path operand has a scalar shadow `.one s` with `s.bad = none`, and decoding
`fastLvl` equals the exact `Lvl.join` of those operands' levels. -/
theorem fastLvl_spec {mf : MFn} {regs : Array Val} {ts : TSh} {op : POp}
    (h : fastLvl mf regs ts op < 4) :
    ts.path.high = false ∧
    (∀ x ∈ fastOpnds op, ∃ s : Sh, shOf ts.regs x = .one s ∧ s.bad = none) ∧
    codeLvl (fastLvl mf regs ts op) =
      (fastOpnds op).foldl (fun l x => l.join (shOf ts.regs x).summary.lvl) .exact := by
  unfold fastLvl at h ⊢
  cases hp : ts.path.high
  · refine ⟨rfl, ?_⟩
    simp only [hp, Bool.false_eq_true, ite_false] at h ⊢
    have two : ∀ a b : Opnd, (opndCode ts.regs a ||| opndCode ts.regs b) < 4 →
        (∀ x ∈ ([a, b] : List Opnd), ∃ s : Sh, shOf ts.regs x = .one s ∧ s.bad = none) ∧
        codeLvl (opndCode ts.regs a ||| opndCode ts.regs b) =
          ([a, b] : List Opnd).foldl (fun l x => l.join (shOf ts.regs x).summary.lvl) .exact := by
      intro a b hab
      obtain ⟨ha, hb⟩ := u8_or_lt4 hab
      obtain ⟨sa, hsa, hba, hca⟩ := opndCode_lt4 ha
      obtain ⟨sb, hsb, hbb, hcb⟩ := opndCode_lt4 hb
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨sa, hsa, hba⟩
        · exact ⟨sb, hsb, hbb⟩
      · rw [← hca, ← hcb, ← lvlCode_join, codeLvl_lvlCode]
        simp [hsa, hsb, Shd.summary, Lvl.join]
    have one : ∀ a : Opnd, opndCode ts.regs a < 4 →
        (∀ x ∈ ([a] : List Opnd), ∃ s : Sh, shOf ts.regs x = .one s ∧ s.bad = none) ∧
        codeLvl (opndCode ts.regs a) =
          ([a] : List Opnd).foldl (fun l x => l.join (shOf ts.regs x).summary.lvl) .exact := by
      intro a ha
      obtain ⟨sa, hsa, hba, hca⟩ := opndCode_lt4 ha
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact ⟨sa, hsa, hba⟩
      · rw [← hca, codeLvl_lvlCode]; simp [hsa, Shd.summary, Lvl.join]
    have if4 : ∀ (cond : Bool) (v : UInt8), (if cond = true then v else 4) < 4 →
        (if cond = true then v else 4) = v ∧ v < 4 := by
      intro cond v hv
      cases cond
      · simp only [Bool.false_eq_true, ite_false] at hv; exact absurd hv (by decide)
      · exact ⟨rfl, hv⟩
    cases op with
    | ibin bop _ _ a b =>
      dsimp only [fastOpnds] at h ⊢
      cases bop <;> dsimp only at h ⊢
      all_goals first
        | exact two a b h
        | (obtain ⟨heq, hv⟩ := if4 _ _ h; rw [heq]; exact two a b hv)
    | fbin _ _ _ a b => exact two a b h
    | fcmp _ _ _ a b => exact two a b h
    | icmp _ _ a b =>
      dsimp only [fastOpnds] at h ⊢
      obtain ⟨heq, hv⟩ := if4 _ _ h; rw [heq]; exact two a b hv
    | fneg _ _ a => exact one a h
    | cast cop _ _ _ a _ =>
      dsimp only [fastOpnds] at h ⊢
      cases cop <;> dsimp only at h ⊢
      all_goals first
        | exact absurd h (by decide)
        | exact one a h
    | gep _ _ base idx _ =>
      dsimp only [fastOpnds] at h ⊢
      rw [← Array.foldl_toList] at h ⊢
      have h0 : opndCode ts.regs base < 4 := by
        have hlt_step : ∀ (ys : List Opnd) (c : UInt8),
            ys.foldl (fun a y => a ||| opndCode ts.regs y) c < 4 → c < 4 := by
          intro ys; induction ys with
          | nil => intro c hc; exact hc
          | cons y ys ihy => intro c hc; exact (u8_or_lt4 (ihy _ hc)).1
        exact hlt_step idx.toList _ h
      obtain ⟨sb, hsb, hbb, hcb⟩ := opndCode_lt4 h0
      rw [← hcb] at h ⊢
      obtain ⟨hall, hfold⟩ := foldl_opndCode_lt4 ts.regs idx.toList sb.lvl h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨sb, hsb, hbb⟩
        · exact hall x hx
      · rw [hfold, codeLvl_lvlCode]
        simp [hsb, Shd.summary, Lvl.join]
    | select c _ _ _ => exact one c h
    | _ => dsimp only at h; exact absurd h (by decide)
  · simp [hp] at h

end AIRLean.Sem.ShadowSound
