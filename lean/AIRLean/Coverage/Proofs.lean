import AIRLean.Coverage.Rules

/-!
# Properties of the coverage claims (`AIRLean.Coverage.Proofs`)
-/

namespace AIRLean.Coverage

/-! ## N -/

theorem ranCls_full (r : Rep) (skipped : Bool) :
    ranCls r skipped = .full ↔ r.own = true ∧ r.total ≤ r.run ∧ r.exact = true ∧ skipped = false := by
  unfold ranCls
  cases r.own <;> cases r.exact <;> cases skipped <;>
    (try simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, ↓reduceIte,
      reduceCtorEq, false_and, true_and, and_false, and_true, Bool.false_eq_true, iff_false, not_and]) <;>
    (try split) <;> (try split) <;> simp <;> omega

theorem stopCls_ne_full (r : Rep) (g : Option String) : stopCls r g ≠ .full := by
  unfold stopCls; repeat' split <;> simp

theorem full_iff (sem : Bool) (f : Fact) :
    classify sem f = .full ↔ sem = true ∧ f.sel = .chosen ∧ ∃ r, f.rep = some r ∧
      r.unsupported = "" ∧ r.error = "" ∧ r.own = true ∧ r.total ≤ r.run ∧ r.exact = true ∧
      f.skipped = false := by
  obtain ⟨sel, rep, skipped, replay⟩ := f
  cases sel <;> cases sem <;> cases rep
  case chosen.true.some r =>
    simp only [classify]
    by_cases h : r.unsupported.isEmpty && r.error.isEmpty
    · simp only [h, ↓reduceIte, ranCls_full]; simp only [Bool.and_eq_true, String.isEmpty_iff] at h; simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, stopCls_ne_full, false_iff]
      rintro ⟨-, -, r', ⟨⟩, hu, he, -⟩; simp [hu, he] at h
  all_goals simp [classify]

/-! ## Counting -/

theorem look_bump (k j : String) (m : List (String × Nat)) :
    look (bump k m) j = look m j + if k = j then 1 else 0 := by
  induction m with
  | nil => by_cases h : k = j <;> simp [bump, look, List.find?, h]
  | cons p _ ih =>
    obtain ⟨k', _⟩ := p
    by_cases h1 : k' = k <;> by_cases h2 : k' = j <;> simp_all [bump, look, Ne.symm]

theorem look_tally (l : List String) (k : String) : look (tally l) k = l.count k := by
  induction l with
  | nil => simp [tally, look]
  | cons x _ ih => simp only [tally, look_bump, ih, List.count_cons]; by_cases h : x = k <;> simp [h]

theorem total_bump (k : String) (m : List (String × Nat)) : total (bump k m) = total m + 1 := by
  induction m with
  | nil => simp [bump, total]
  | cons p _ ih => obtain ⟨k', _⟩ := p; by_cases h : k' = k <;> simp_all [bump, total] <;> omega

theorem total_tally (l : List String) : total (tally l) = l.length := by
  induction l with
  | nil => simp [tally, total]
  | cons _ _ ih => simp [tally, total_bump, ih]

theorem bump_pos (k : String) (m : List (String × Nat)) (h : ∀ p ∈ m, 0 < p.2) :
    ∀ p ∈ bump k m, 0 < p.2 := by
  induction m with
  | nil => simp [bump]
  | cons q _ ih =>
    obtain ⟨k', _⟩ := q
    by_cases hk : k' = k <;> simp only [bump, hk, ite_true, ite_false, List.mem_cons]
    · rintro p (rfl | hp)
      · simp
      · exact h p (.tail _ hp)
    · rintro p (rfl | hp)
      · exact h _ (.head _)
      · exact ih (fun p hp => h p (.tail _ hp)) p hp

theorem tally_pos (l : List String) : ∀ p ∈ tally l, 0 < p.2 := by
  induction l with | nil => simp [tally] | cons x _ ih => exact bump_pos x _ ih

theorem indices_length (p : Cls → Bool) (cs : List Cls) (i : Nat) :
    (indices p cs i).length = cs.countP p := by
  induction cs generalizing i with
  | nil => simp [indices]
  | cons c _ ih => by_cases h : p c <;> simp [indices, h, ih]

theorem count_filterMap (g : Cls → Option String) (cs : List Cls) (k : String) :
    (cs.filterMap g).count k = cs.countP (fun c => g c == some k) := by
  induction cs with
  | nil => simp
  | cons c _ ih => cases h : g c <;> simp [h, ih, List.countP_cons, List.count_cons]

/-! ## Every launch on one line -/

theorem accounted_cls (cs : List Cls) :
    let c := claimsOf cs
    c.full + c.sampled.length + c.timeLimited.length + c.generated + c.represented +
      c.appleReplayed + total c.notAnalysed = c.launches := by
  simp only [claimsOf, indices_length, total_tally]
  induction cs with
  | nil => simp
  | cons c _ ih =>
    simp only [List.count_cons, List.countP_cons, List.filterMap_cons, List.length_cons, beq_iff_eq] at ih ⊢
    cases c <;> simp [Cls.reason?] <;> omega

theorem accounted (sem : Bool) (fs : List Fact) :
    let c := claims sem fs
    c.full + c.sampled.length + c.timeLimited.length + c.generated + c.represented +
      c.appleReplayed + total c.notAnalysed = c.launches := accounted_cls _

theorem launches_eq (sem : Bool) (fs : List Fact) : (claims sem fs).launches = fs.length := by
  simp [claims, claimsOf]

theorem complete_iff (sem : Bool) (fs : List Fact) :
    (claims sem fs).full = (claims sem fs).launches ↔ ∀ f ∈ fs, classify sem f = .full := by
  simp only [claims, claimsOf, List.count_eq_length, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact ⟨fun h f hf => (h f hf).symm, fun h f hf => (h f hf).symm⟩

/-! ## Reasons -/

theorem look_gaps (sem : Bool) (fs : List Fact) (r : String) :
    look (claims sem fs).notAnalysed r = fs.countP (fun f => (classify sem f).reason? == some r) := by
  simp only [claims, claimsOf, look_tally, count_filterMap, List.countP_map]; rfl

theorem gap_kept (sem : Bool) (fs : List Fact) (f : Fact) (hf : f ∈ fs) (r : String)
    (g : Option String) (h : classify sem f = .gap r g) : 0 < look (claims sem fs).notAnalysed r := by
  rw [look_gaps]; exact List.countP_pos_iff.mpr ⟨f, hf, by simp [h, Cls.reason?]⟩

theorem stopCls_replay (r : Rep) (g : Option String) :
    ((stopCls r g).replay?).isSome = ((stopCls r g).reason? == some appleCode) := by
  unfold stopCls; dsimp only; split
  · split <;> simp [Cls.replay?, Cls.reason?]
  · rename_i h; simp only [beq_iff_eq] at h; simp [Cls.replay?, Cls.reason?, h]

theorem ranCls_replay (r : Rep) (s : Bool) : (ranCls r s).replay? = none ∧ (ranCls r s).reason? = none := by
  unfold ranCls; split
  · simp [Cls.replay?, Cls.reason?]
  · split <;> split <;> simp [Cls.replay?, Cls.reason?]

theorem replay_iff (sem : Bool) (f : Fact) :
    ((classify sem f).replay?).isSome = ((classify sem f).reason? == some appleCode) := by
  obtain ⟨sel, rep, skipped, replay⟩ := f
  cases sel <;> cases sem <;> cases rep
  case chosen.true.some r =>
    simp only [classify]
    by_cases h : r.unsupported.isEmpty && r.error.isEmpty
    · simp only [h, ↓reduceIte, (ranCls_replay r skipped).1, (ranCls_replay r skipped).2]; decide
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact stopCls_replay r replay
  all_goals simp only [classify, Cls.replay?, Cls.reason?, Option.isSome_none]; decide

theorem apple_split (sem : Bool) (fs : List Fact) :
    total (claims sem fs).appleNotReplayed = look (claims sem fs).notAnalysed appleCode := by
  rw [look_gaps]
  simp only [claims, claimsOf, total_tally, List.length_filterMap_eq_countP, List.countP_map]
  congr 1; funext f; exact replay_iff sem f

private theorem gap_apple_le (cs : List Cls) :
    (cs.filterMap Cls.reason?).length + cs.count .appleReplayed ≤ cs.length := by
  induction cs with
  | nil => simp
  | cons c _ ih => cases c <;> simp [Cls.reason?, List.count_cons, List.filterMap_cons] <;> omega

theorem nothing_cls (cs : List Cls) :
    (claimsOf cs).nothing = true ↔ ∀ c ∈ cs, c.reason?.isSome ∨ c = .appleReplayed := by
  simp only [Claims.nothing, claimsOf, total_tally, beq_iff_eq]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hle := gap_apple_le cs
    simp only [Cls.reason?] at ih
    cases c <;> simp [Cls.reason?, List.count_cons, List.filterMap_cons]
    all_goals first | (rw [← ih]; constructor <;> intro <;> omega) | (intro h; omega)

theorem nothing_iff (sem : Bool) (fs : List Fact) :
    (claims sem fs).nothing = true ↔
      ∀ f ∈ fs, (classify sem f).reason?.isSome ∨ classify sem f = .appleReplayed := by
  simp only [claims, nothing_cls, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-! ## The fraction -/

theorem below_zero (full launches den : Nat) : below full launches 0 den = false := by simp [below]

theorem below_complete (n num den : Nat) (hn : 0 < n) (h : num ≤ den) : below n n num den = false := by
  simp only [below, Nat.pos_iff_ne_zero.mp hn, ite_false, decide_eq_false_iff_not, Nat.not_lt]
  rw [Nat.mul_comm n den]; exact Nat.mul_le_mul_right n h

theorem below_mono (full launches n1 d1 n2 d2 : Nat) (hd2 : 0 < d2)
    (hle : n1 * d2 ≤ n2 * d1) (h : below full launches n1 d1 = true) :
    below full launches n2 d2 = true := by
  unfold below at h ⊢; split at h <;> simp only [*, ite_true, ite_false, decide_eq_true_eq] at h ⊢
  · exact Nat.pos_of_ne_zero fun h2 => by subst h2; have := Nat.mul_pos h hd2; simp at hle; omega
  · have h1 := Nat.mul_lt_mul_of_pos_right h hd2
    have h2 := Nat.mul_le_mul_right launches hle
    have h3 : full * d2 * d1 < n2 * launches * d1 := by
      have := Nat.mul_right_comm full d2 d1
      have := Nat.mul_right_comm n1 launches d2
      have := Nat.mul_right_comm n2 d1 launches; omega
    exact Nat.lt_of_mul_lt_mul_right h3

end AIRLean.Coverage
