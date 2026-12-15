import AIRLean.Coverage.Rules

/-!
# Properties of the coverage claims

* `full_iff`: a launch counts toward N exactly when the interpreter ran, the filters chose it,
  its own report has no stop and no error, every threadgroup of its grid ran, its inputs were
  exact and the recorder kept its snapshots.
* `accounted`, `launches_eq`: every launch is on exactly one line: the lines add up to M, the
  number of launches recorded.
* `complete_iff`: N = M exactly when every launch counts toward N.
* `look_gaps`, `gap_kept`: the count of each reason is the number of launches with that reason,
  so a launch that is not analysed is never dropped from the block; `tally_pos`: no reason is
  listed with count 0.
* `apple_split`: the reasons stage A did not replay Apple launches add up to the "Apple code"
  count.
* `nothing_iff`: the count test of "none of the M launches was analysed" holds exactly when no
  launch was analysed in any way.
* `below_complete`, `below_zero`, `below_mono`: the `--require-coverage` test is the exact
  fraction comparison: a complete run passes every threshold up to 1, threshold 0 always passes,
  and a run below a threshold is below every larger one.
-/

namespace AIRLean.Coverage

/-! ## N -/

theorem ranCls_full (r : Rep) (skipped : Bool) :
    ranCls r skipped = .full ↔
      r.own = true ∧ r.total ≤ r.run ∧ r.exact = true ∧ skipped = false := by
  unfold ranCls
  cases r.own <;> simp only [Bool.not_false, Bool.not_true, ite_true, reduceCtorEq,
    false_and, Bool.false_eq_true, ite_false, true_and]
  by_cases hr : r.run < r.total
  · simp only [hr, ite_true]
    constructor
    · split <;> simp
    · intro h; exact absurd h.1 (Nat.not_le.mpr hr)
  · simp only [hr, ite_false, Nat.not_lt.mp hr, true_and]
    cases r.exact <;> cases skipped <;> simp

theorem stopCls_ne_full (r : Rep) (g : Option String) : stopCls r g ≠ .full := by
  unfold stopCls
  split
  · split <;> simp
  · simp

theorem full_iff (sem : Bool) (f : Fact) :
    classify sem f = .full ↔ sem = true ∧ f.sel = .chosen ∧ ∃ r, f.rep = some r ∧
      r.unsupported = "" ∧ r.error = "" ∧ r.own = true ∧ r.total ≤ r.run ∧ r.exact = true ∧
      f.skipped = false := by
  obtain ⟨sel, rep, skipped, replay⟩ := f
  cases sel <;> cases sem <;> cases rep
  case chosen.true.some r =>
    simp only [classify]
    by_cases h : r.unsupported.isEmpty && r.error.isEmpty
    · simp only [h, ↓reduceIte, ranCls_full]
      simp only [Bool.and_eq_true, String.isEmpty_iff] at h
      simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, stopCls_ne_full, false_iff]
      rintro ⟨-, -, r', hr, hu, he, -⟩
      cases hr
      simp [hu, he] at h
  all_goals simp [classify]

/-! ## Counting -/

theorem look_bump (k j : String) (m : List (String × Nat)) :
    look (bump k m) j = look m j + if k = j then 1 else 0 := by
  induction m with
  | nil => by_cases h : k = j <;> simp [bump, look, List.find?, h]
  | cons p r ih =>
    obtain ⟨k', n⟩ := p
    by_cases h1 : k' = k
    · subst h1
      by_cases h2 : k' = j <;> simp [bump, look, h2]
    · simp only [bump, h1, ite_false]
      by_cases h2 : k' = j
      · subst h2; simp [look, Ne.symm h1]
      · simp only [look, List.find?_cons, h2, decide_false] at ih ⊢
        exact ih

theorem look_tally (l : List String) (k : String) : look (tally l) k = l.count k := by
  induction l with
  | nil => simp [tally, look]
  | cons x xs ih =>
    simp only [tally, look_bump, ih, List.count_cons]
    by_cases h : x = k <;> simp [h]

theorem total_bump (k : String) (m : List (String × Nat)) : total (bump k m) = total m + 1 := by
  induction m with
  | nil => simp [bump, total]
  | cons p r ih =>
    obtain ⟨k', n⟩ := p
    by_cases h : k' = k <;> simp_all [bump, total] <;> omega

theorem total_tally (l : List String) : total (tally l) = l.length := by
  induction l with
  | nil => simp [tally, total]
  | cons x xs ih => simp [tally, total_bump, ih]

theorem bump_pos (k : String) (m : List (String × Nat)) (h : ∀ p ∈ m, 0 < p.2) :
    ∀ p ∈ bump k m, 0 < p.2 := by
  induction m with
  | nil => simp [bump]
  | cons q r ih =>
    obtain ⟨k', n⟩ := q
    by_cases hk : k' = k
    · simp only [bump, hk, ite_true, List.mem_cons]
      rintro p (rfl | hp)
      · simp
      · exact h p (List.mem_cons_of_mem _ hp)
    · simp only [bump, hk, ite_false, List.mem_cons]
      rintro p (rfl | hp)
      · exact h _ List.mem_cons_self
      · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) p hp

theorem tally_pos (l : List String) : ∀ p ∈ tally l, 0 < p.2 := by
  induction l with
  | nil => simp [tally]
  | cons x xs ih => exact bump_pos x _ ih

theorem indices_length (p : Cls → Bool) (cs : List Cls) (i : Nat) :
    (indices p cs i).length = cs.countP p := by
  induction cs generalizing i with
  | nil => simp [indices]
  | cons c cs ih => by_cases h : p c <;> simp [indices, h, ih]

theorem count_filterMap (g : Cls → Option String) (cs : List Cls) (k : String) :
    (cs.filterMap g).count k = cs.countP (fun c => g c == some k) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    cases h : g c <;> simp [h, ih, List.countP_cons, List.count_cons]

/-! ## Every launch on one line -/

/-- The lines of the block a class adds to (one each). -/
def lines (c : Cls) : Nat :=
  (if c = .full then 1 else 0) + (if c = .sampled then 1 else 0) +
    (if c = .timeLimited then 1 else 0) + (if c = .generated then 1 else 0) +
    (if c = .represented then 1 else 0) + (if c = .appleReplayed then 1 else 0) +
    (c.reason?.map fun _ => 1).getD 0

theorem lines_one (c : Cls) : lines c = 1 := by
  cases c <;> simp [lines, Cls.reason?]

theorem accounted_cls (cs : List Cls) :
    let c := claimsOf cs
    c.full + c.sampled.length + c.timeLimited.length + c.generated + c.represented +
      c.appleReplayed + total c.notAnalysed = c.launches := by
  simp only [claimsOf, indices_length, total_tally]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h1 := lines_one c
    simp only [List.count_cons, List.countP_cons, List.filterMap_cons, List.length_cons,
      beq_iff_eq] at ih ⊢
    cases c <;> simp [Cls.reason?, lines] at h1 ⊢ <;> omega

theorem accounted (sem : Bool) (fs : List Fact) :
    let c := claims sem fs
    c.full + c.sampled.length + c.timeLimited.length + c.generated + c.represented +
      c.appleReplayed + total c.notAnalysed = c.launches :=
  accounted_cls _

theorem launches_eq (sem : Bool) (fs : List Fact) : (claims sem fs).launches = fs.length := by
  simp [claims, claimsOf]

theorem complete_iff (sem : Bool) (fs : List Fact) :
    (claims sem fs).full = (claims sem fs).launches ↔ ∀ f ∈ fs, classify sem f = .full := by
  simp only [claims, claimsOf]
  rw [List.count_eq_length]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h f hf => (h f hf).symm, fun h f hf => (h f hf).symm⟩

/-! ## Reasons -/

theorem look_gaps (sem : Bool) (fs : List Fact) (r : String) :
    look (claims sem fs).notAnalysed r = fs.countP (fun f => (classify sem f).reason? == some r) := by
  simp only [claims, claimsOf, look_tally, count_filterMap, List.countP_map]
  rfl

/-- A launch that is not analysed is counted under its reason. -/
theorem gap_kept (sem : Bool) (fs : List Fact) (f : Fact) (hf : f ∈ fs) (r : String)
    (g : Option String) (h : classify sem f = .gap r g) :
    0 < look (claims sem fs).notAnalysed r := by
  rw [look_gaps]
  exact List.countP_pos_iff.mpr ⟨f, hf, by simp [h, Cls.reason?]⟩

theorem stopCls_replay (r : Rep) (g : Option String) :
    ((stopCls r g).replay?).isSome = ((stopCls r g).reason? == some appleCode) := by
  unfold stopCls
  split
  · split <;> simp [Cls.replay?, Cls.reason?]
  · rename_i h
    simp only [Cls.replay?, Cls.reason?, Option.isSome_none]
    simp only [beq_iff_eq] at h
    simp [h]

theorem ranCls_replay (r : Rep) (s : Bool) :
    (ranCls r s).replay? = none ∧ (ranCls r s).reason? = none := by
  unfold ranCls
  repeat' split
  all_goals simp [Cls.replay?, Cls.reason?]

theorem replay_iff (sem : Bool) (f : Fact) :
    ((classify sem f).replay?).isSome = ((classify sem f).reason? == some appleCode) := by
  obtain ⟨sel, rep, skipped, replay⟩ := f
  cases sel <;> cases sem <;> cases rep
  case chosen.true.some r =>
    simp only [classify]
    by_cases h : r.unsupported.isEmpty && r.error.isEmpty
    · simp only [h, ↓reduceIte, (ranCls_replay r skipped).1, (ranCls_replay r skipped).2]
      decide
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact stopCls_replay r replay
  all_goals simp only [classify, Cls.replay?, Cls.reason?, Option.isSome_none]; decide

theorem apple_split (sem : Bool) (fs : List Fact) :
    total (claims sem fs).appleNotReplayed = look (claims sem fs).notAnalysed appleCode := by
  rw [look_gaps]
  simp only [claims, claimsOf, total_tally, List.length_filterMap_eq_countP, List.countP_map]
  congr 1
  funext f
  simp only [Function.comp_apply]
  exact replay_iff sem f

theorem nothing_cls (cs : List Cls) :
    (claimsOf cs).nothing = true ↔ ∀ c ∈ cs, c.reason?.isSome ∨ c = .appleReplayed := by
  have ha := accounted_cls cs
  simp only [claimsOf, indices_length, total_tally] at ha
  simp only [Claims.nothing, claimsOf, total_tally, beq_iff_eq]
  constructor
  · intro h c hc
    have pos (p : Cls → Bool) (hp : p c = true) : 0 < cs.countP p :=
      List.countP_pos_iff.mpr ⟨c, hc, hp⟩
    cases c with
    | gap r g => simp [Cls.reason?]
    | appleReplayed => simp
    | full => have := pos (· == .full) (by simp); simp only [List.count] at ha h; omega
    | sampled => have := pos (· == .sampled) (by simp); omega
    | timeLimited => have := pos (· == .timeLimited) (by simp); omega
    | generated => have := pos (· == .generated) (by simp); simp only [List.count] at ha h; omega
    | represented => have := pos (· == .represented) (by simp); simp only [List.count] at ha h; omega
  · intro h
    have zero (x : Cls) (hx : x.reason? = none) (hx' : x ≠ .appleReplayed) :
        cs.countP (· == x) = 0 :=
      List.countP_eq_zero.mpr fun c hc he => by
        have := h c hc
        simp only [beq_iff_eq] at he
        subst he
        simp_all
    have h1 := zero .full rfl (by simp)
    have h2 := zero .sampled rfl (by simp)
    have h3 := zero .timeLimited rfl (by simp)
    have h4 := zero .generated rfl (by simp)
    have h5 := zero .represented rfl (by simp)
    simp only [List.count] at ha ⊢
    omega

/-- Nothing analysed: the count test equals "every launch is a gap or Apple code only the GPU
replay checked". -/
theorem nothing_iff (sem : Bool) (fs : List Fact) :
    (claims sem fs).nothing = true ↔
      ∀ f ∈ fs, (classify sem f).reason?.isSome ∨ classify sem f = .appleReplayed := by
  simp only [claims, nothing_cls, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-! ## The fraction -/

theorem below_zero (full launches den : Nat) : below full launches 0 den = false := by
  simp [below]

theorem below_complete (n num den : Nat) (hn : 0 < n) (h : num ≤ den) :
    below n n num den = false := by
  simp only [below, Nat.pos_iff_ne_zero.mp hn, ite_false, decide_eq_false_iff_not, Nat.not_lt]
  rw [Nat.mul_comm n den]
  exact Nat.mul_le_mul_right n h

theorem below_mono (full launches n1 d1 n2 d2 : Nat) (hd2 : 0 < d2)
    (hle : n1 * d2 ≤ n2 * d1) (h : below full launches n1 d1 = true) :
    below full launches n2 d2 = true := by
  unfold below at h ⊢
  by_cases hl : launches = 0
  · simp only [hl, ite_true, decide_eq_true_eq] at h ⊢
    exact Nat.pos_of_ne_zero fun h2 => by
      subst h2
      have : 0 < n1 * d2 := Nat.mul_pos h hd2
      simp at hle
      omega
  · simp only [hl, ite_false, decide_eq_true_eq] at h ⊢
    apply Nat.lt_of_mul_lt_mul_right (a := d1)
    calc full * d2 * d1 = full * d1 * d2 := Nat.mul_right_comm _ _ _
      _ < n1 * launches * d2 := Nat.mul_lt_mul_of_pos_right h hd2
      _ = n1 * d2 * launches := Nat.mul_right_comm _ _ _
      _ ≤ n2 * d1 * launches := Nat.mul_le_mul_right _ hle
      _ = n2 * launches * d1 := Nat.mul_right_comm _ _ _

end AIRLean.Coverage
