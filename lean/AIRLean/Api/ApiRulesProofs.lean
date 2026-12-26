import AIRLean.Api.ApiRules

/-!
# Formal Execution Semantics & Soundness Proofs for Metal API Rules (`AIRLean.Api.ApiRulesProofs`)

Proof-only module decoupled from `airlean-bin` (`AIRLean.Api.ApiRules` holds all runtime rules
and trace types). Preserves the exact `AIRLean.ApiRules` namespace and all audited theorems:
* `definite_sound`, `excluded_status`, `excluded_seen`, `excluded_signal`, `excluded_access`
* `concurrent_sound`, `residency_complete`
* `how_ofString_aliasable`, `how_isDestroy_aliasable`, `aliasable_standalone_not_definite`,
  `aliasable_definite_requires_exact_overlap`, `aliasable_completed_none`
-/

namespace AIRLean.ApiRules

/-- The table's `sig` flags cover every signal (computed by `AIRLean.Rec.apiTable`). -/
def Wf (t : Trace) : Prop := ∀ s ∈ t.signals, ∀ xi, t.cb s.cb = some xi → xi.sig = true

/-! ## Executions -/

/-- `y` is queued behind `x` on the real queues `Q`. -/
def QBefore (t : Trace) (Q : Nat → Nat) (x y : Nat) : Prop :=
  Q x = Q y ∧ ∃ xi yi j k, t.cb x = some xi ∧ t.cb y = some yi ∧ xi.queued = some j ∧
    yi.queued = some k ∧ j < k

/-- The real queues agree with the recorded ones where those are known. -/
def Agrees (t : Trace) (Q : Nat → Nat) : Prop := ∀ x xi, t.cb x = some xi → xi.q ≠ 0 → Q x = xi.q

/-- Something the program learnt that the recorder may not have seen: at host position `m`,
event `ev` had a value of at least `v`; or command buffer `x` had completed. -/
inductive Obs where
  | event (ev v m : Nat)
  | done (x m : Nat)

/-- An observation holds in execution `g`. -/
def Explained (t : Trace) (g : Nat → Nat) : Obs → Prop
  | .event ev v m => (∃ s ∈ t.signals, s.ev = ev ∧ v ≤ s.v ∧ g s.cb ≤ m) ∨
      (∃ h ∈ t.hostSets, h.ev = ev ∧ v ≤ h.v ∧ h.n ≤ m)
  | .done x m => g x ≤ m

/-- A-REPORT: a completion learnt at `m` agrees with every later status read of that command
buffer and of those queued before it. -/
def Admissible (t : Trace) (Q : Nat → Nat) : Obs → Prop
  | .event .. => True
  | .done x m => ∀ r ∈ t.releases, ∀ p ∈ r.pending, m ≤ r.n → (p.cb = x ∨ QBefore t Q p.cb x) →
      badStatus p.status = true

/-- What every execution satisfies, given the recording, the real queues and what the program
learnt (`K`). -/
structure Consistent (t : Trace) (Q : Nat → Nat) (K : List Obs) (g : Nat → Nat) : Prop where
  commit : ∀ x xi k, t.cb x = some xi → xi.commit = some k → k < g x
  host : ∀ x xi m, t.cb x = some xi → xi.host = some m → g x ≤ m
  complete : ∀ x xi m, t.cb x = some xi → xi.complete = some m → g x ≤ m
  status : ∀ r ∈ t.releases, ∀ p ∈ r.pending, badStatus p.status = true → g p.cb ≤ r.n
  queue : ∀ x y, QBefore t Q x y → g x ≤ g y
  waits : ∀ w ∈ t.waits, (∃ s ∈ t.signals, s.ev = w.ev ∧ w.v ≤ s.v ∧ g s.cb ≤ g w.cb) ∨
      (∃ h ∈ t.hostSets, h.ev = w.ev ∧ w.v ≤ h.v ∧ h.n ≤ g w.cb)
  obs : ∀ o ∈ K, Explained t g o

/-- **The bug.** Release `r` freed, reset, or provably aliased (with exact physical heap overlap
before completion) the buffer while command buffer `p.cb`, which runs and whose work reads or
writes the buffer (A-ACCESS) — and which has unretained references whenever `r.how.isDestroy`
(A-RETAIN) — used it; and whatever the program learnt (admissible `K`), on any real queues, if
the run it saw is possible (`g0`), so is one that runs `p.cb`'s work after the release. -/
def UseAfterFree (t : Trace) (r : Release) (p : Pending) : Prop :=
  reclaims r p = true ∧ p.access = true ∧
  (∃ ci, t.cb p.cb = some ci ∧ (r.how.isDestroy = true → ci.unretained = true) ∧
    (p.committed = true ∨ ci.commit.isSome = true)) ∧
  ∀ Q, Agrees t Q → ∀ K : List Obs, (∀ o ∈ K, Admissible t Q o) →
    ∀ g0, Consistent t Q K g0 → ∃ g, Consistent t Q K g ∧ r.n < g p.cb

/-! ## Lemmas -/

theorem lookup_mem {β : Type} (l : List (Nat × β)) (k : Nat) (v : β)
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp h; simp

private theorem commitAfter_iff {ci : CB} {n : Nat} :
    commitAfter ci n = true ↔ ∃ k, ci.commit = some k ∧ n < k := by
  unfold commitAfter; cases ci.commit <;> simp

private theorem atOrBefore_iff {o : Option Nat} {n : Nat} :
    atOrBefore o n = true ↔ ∃ m, o = some m ∧ m ≤ n := by
  unfold atOrBefore; cases o <;> simp

theorem qbefore_trans {t : Trace} {Q : Nat → Nat} {x y z : Nat}
    (h1 : QBefore t Q x y) (h2 : QBefore t Q y z) : QBefore t Q x z := by
  obtain ⟨hq1, xi, yi, j, k, hx, hy, hj, hk, hjk⟩ := h1
  obtain ⟨hq2, yi', zi, k', l, hy', hz, hk', hl, hkl⟩ := h2
  rw [hy] at hy'; cases hy'; rw [hk] at hk'; cases hk'
  exact ⟨hq1.trans hq2, xi, zi, j, l, hx, hz, hj, hl, Nat.lt_trans hjk hkl⟩

/-- The command buffers that may have to run after `c` in an execution that delays `c`. -/
def Down (t : Trace) (Q : Nat → Nat) (c x : Nat) : Prop := x = c ∨ QBefore t Q c x

theorem down_closed {t : Trace} {Q : Nat → Nat} {c x y : Nat} (hx : Down t Q c x)
    (h : QBefore t Q x y) : Down t Q c y := by
  rcases hx with rfl | hx
  · exact Or.inr h
  · exact Or.inr (qbefore_trans hx h)

/-- Every command buffer of `Down` is in the rule's `downE` set. -/
theorem downE_of_down {t : Trace} {Q : Nat → Nat} (hQ : Agrees t Q) {c x : Nat} {ci xi : CB}
    (hc : t.cb c = some ci) (hx : t.cb x = some xi) (hd : Down t Q c x) : downE c ci (x, xi) = true := by
  rcases hd with rfl | ⟨hq, ci', xi', j, k, hc', hx', hj, hk, hjk⟩
  · simp [downE]
  · rw [hc] at hc'; cases hc'; rw [hx] at hx'; cases hx'
    have hs : sameQ ci xi = true := by
      unfold sameQ
      by_cases h1 : ci.q = 0
      · simp [h1]
      by_cases h2 : xi.q = 0
      · simp [h2]
      have : ci.q = xi.q := by rw [← hQ c ci hc h1, ← hQ x xi hx h2, hq]
      simp [this]
    simp [downE, behind, hs, hj, hk, hjk]

theorem down_entry {t : Trace} {Q : Nat → Nat} {c x : Nat} {ci : CB} (hc : t.cb c = some ci)
    (hd : Down t Q c x) : ∃ xi, t.cb x = some xi := by
  rcases hd with rfl | ⟨_, _, xi, _, _, _, hx, _⟩
  · exact ⟨ci, hc⟩
  · exact ⟨xi, hx⟩

theorem mem_badReads {t : Trace} {x m : Nat} :
    (x, m) ∈ badReads t ↔ ∃ r ∈ t.releases, ∃ p ∈ r.pending, p.cb = x ∧ badStatus p.status = true ∧ r.n = m := by
  simp only [badReads, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, p, ⟨hp, hb⟩, rfl, rfl⟩; exact ⟨r, hr, p, hp, rfl, hb, rfl⟩
  · rintro ⟨r, hr, p, hp, rfl, hb, rfl⟩; exact ⟨r, hr, p, ⟨hp, hb⟩, rfl, rfl⟩

/-- The facts a DEFINITE verdict gives. -/
theorem definite_facts {t : Trace} {r : Release} {p : Pending}
    (hd : (uafTier t (badReads t) r p).1 = .definite) :
    ∃ ci, t.cb p.cb = some ci ∧ (r.how.isDestroy = true → ci.unretained = true) ∧
      (p.committed = true ∨ ci.commit.isSome = true) ∧
      badStatus p.status = false ∧ reclaims r p = true ∧ p.access = true ∧
      (commitAfter ci r.n = true ∨ flags t (badReads t) p.cb ci r.n = ⟨false, false⟩) := by
  unfold uafTier at hd
  cases hcb : t.cb p.cb with
  | none =>
    simp only [hcb, Option.isSome_none, Bool.false_and] at hd
    repeat' (split at hd <;> try cases hd)
  | some ci =>
    simp only [hcb, Option.getD_some, Option.isSome_some, Bool.true_and] at hd
    repeat' (split at hd <;> try cases hd)
    rename_i h1 h2 h3 h4
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or, not_and] at h1 h2 h3 h4
    refine ⟨ci, rfl, fun hd' => ?_, ?_, ?_, ?_, h4.1, ?_⟩ <;> try grind
    cases hf : flags t (badReads t) p.cb ci r.n with
    | mk a b => cases hca : commitAfter ci r.n <;> cases a <;> cases b <;> simp_all

theorem how_ofString_aliasable : How.ofString? "aliasable" = some .aliasable := rfl

theorem how_isDestroy_aliasable : How.isDestroy .aliasable = false := rfl

/-- **Zero-FP for standalone `makeAliasable`**: without a proven exact overlapping heap
allocation (`aliasOverlapExact = false`), an `.aliasable` release never produces `DEFINITE`. -/
theorem aliasable_standalone_not_definite {t : Trace} {bads : List (Nat × Nat)}
    {r : Release} {p : Pending}
    (hhow : r.how = .aliasable) (hno : p.aliasOverlapExact = false) :
    (uafTier t bads r p).1 ≠ .definite := by
  unfold uafTier
  have hrec : reclaims r p = false := by simp [reclaims, hhow, How.isDestroy, hno]
  simp only [hrec, Bool.not_false]
  split <;> simp

/-- **An `.aliasable` DEFINITE verdict requires exact heap overlap and buffer access**:
whenever `r.how = .aliasable` yields `DEFINITE`, both `p.aliasOverlapExact = true`
(grounded in `AIRLean.HeapAlias.aliasOverlap_exact_sound`) and `p.access = true` hold. -/
theorem aliasable_definite_requires_exact_overlap {t : Trace} {r : Release} {p : Pending}
    (hhow : r.how = .aliasable) (hd : (uafTier t (badReads t) r p).1 = .definite) :
    p.aliasOverlapExact = true ∧ p.access = true := by
  obtain ⟨_, _, _, _, _, hrec, hacc, _⟩ := definite_facts hd
  simp [reclaims, hhow, How.isDestroy] at hrec
  exact ⟨hrec, hacc⟩

/-- **Clean after completion**: a release on an already-completed command buffer
(`badStatus p.status = true`) produces `.none`. -/
theorem aliasable_completed_none {t : Trace} {bads : List (Nat × Nat)}
    {r : Release} {p : Pending} (hb : badStatus p.status = true) :
    (uafTier t bads r p).1 = .none := by
  unfold uafTier; simp [hb]

/-! ## Soundness of DEFINITE -/

open Classical in
/-- **A DEFINITE use-after-free is one**: the rule's conditions imply `UseAfterFree`. -/
theorem definite_sound {t : Trace} (hw : Wf t) {r : Release} {p : Pending} (hr : r ∈ t.releases)
    (hp : p ∈ r.pending) (hd : (uafTier t (badReads t) r p).1 = .definite) : UseAfterFree t r p := by
  obtain ⟨ci, hc, hu, hcom, hst, hfree, hacc, hcase⟩ := definite_facts hd
  refine ⟨hfree, hacc, ⟨ci, hc, hu, hcom⟩, ?_⟩
  intro Q hQ K hK g0 h0
  rcases hcase with hca | hfl
  · obtain ⟨k, hk, hlt⟩ := commitAfter_iff.mp hca
    exact ⟨g0, h0, Nat.lt_trans hlt (h0.commit _ _ _ hc hk)⟩
  simp only [flags, Flags.mk.injEq, List.any_eq_false] at hfl
  have nseen : ∀ x xi, t.cb x = some xi → Down t Q p.cb x → seenE (badReads t) r.n (x, xi) = false := by
    intro x xi hx hdx
    have := hfl.1 (x, xi) (lookup_mem _ _ _ hx)
    have hde := downE_of_down hQ hc hx hdx
    simp_all
  let g : Nat → Nat := fun x => if Down t Q p.cb x then max (g0 x) (r.n + 1) else g0 x
  have hge : ∀ x, g0 x ≤ g x := fun x => by dsimp only [g]; split <;> omega
  have hdown : ∀ x, Down t Q p.cb x → g x = max (g0 x) (r.n + 1) := fun x h => by simp [g, h]
  have hnot : ∀ x, ¬ Down t Q p.cb x → g x = g0 x := fun x h => by simp [g, h]
  have hbound : ∀ x m, g0 x ≤ m → (Down t Q p.cb x → r.n < m) → g x ≤ m := fun x m h1 h2 => by
    by_cases hx : Down t Q p.cb x
    · rw [hdown x hx]; have := h2 hx; omega
    · rw [hnot x hx]; exact h1
  have hsame : ∀ s ∈ t.signals, g s.cb = g0 s.cb := by
    intro s hs
    by_cases hx : Down t Q p.cb s.cb
    · obtain ⟨xi, hx'⟩ := down_entry hc hx
      have hde := downE_of_down hQ hc hx' hx
      have hsg := hw s hs xi hx'
      have hca : commitAfter xi r.n = true := by
        have := hfl.2 (s.cb, xi) (lookup_mem _ _ _ hx')
        cases hc' : commitAfter xi r.n <;> simp_all
      obtain ⟨k, hk, hlt⟩ := commitAfter_iff.mp hca
      have := h0.commit _ _ _ hx' hk
      rw [hdown _ hx]; omega
    · exact hnot _ hx
  refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hdown _ (Or.inl rfl)]; omega⟩
  · intro x xi k hx hk; exact Nat.lt_of_lt_of_le (h0.commit x xi k hx hk) (hge x)
  · intro x xi m hx hm
    refine hbound x m (h0.host x xi m hx hm) fun hdx => ?_
    have := nseen x xi hx hdx; simp [seenE, atOrBefore, hm] at this; omega
  · intro x xi m hx hm
    refine hbound x m (h0.complete x xi m hx hm) fun hdx => ?_
    have := nseen x xi hx hdx; simp [seenE, atOrBefore, hm] at this; omega
  · intro r' hr' p' hp' hb
    refine hbound p'.cb r'.n (h0.status r' hr' p' hp' hb) fun hdx => ?_
    obtain ⟨xi, hx⟩ := down_entry hc hdx
    have hns := nseen _ xi hx hdx
    have hmem : (p'.cb, r'.n) ∈ badReads t := mem_badReads.mpr ⟨r', hr', p', hp', rfl, hb, rfl⟩
    simp only [seenE, Bool.or_eq_false_iff, List.any_eq_false] at hns
    have := hns.2 _ hmem; simp at this; omega
  · intro x y hxy
    by_cases hx : Down t Q p.cb x
    · rw [hdown x hx, hdown y (down_closed hx hxy)]; have := h0.queue x y hxy; omega
    · rw [hnot x hx]; exact Nat.le_trans (h0.queue x y hxy) (hge y)
  · intro w hw'
    rcases h0.waits w hw' with ⟨s, hs, he, hv, hle⟩ | ⟨h, hh, he, hv, hle⟩
    · exact Or.inl ⟨s, hs, he, hv, by rw [hsame s hs]; exact Nat.le_trans hle (hge _)⟩
    · exact Or.inr ⟨h, hh, he, hv, Nat.le_trans hle (hge _)⟩
  · intro o ho
    have hex := h0.obs o ho
    cases o with
    | event ev v m =>
      rcases hex with ⟨s, hs, he, hv, hle⟩ | hh
      · exact Or.inl ⟨s, hs, he, hv, by rw [hsame s hs]; exact hle⟩
      · exact Or.inr hh
    | done x m =>
      refine hbound x m hex fun hdx => Classical.byContradiction fun hm => ?_
      have := hK _ ho r hr p hp (by omega) (by rcases hdx with rfl | h; exact .inl rfl; exact .inr h)
      rw [hst] at this; cases this

/-! ## The excluded cases -/

/-- A status read that says done: no execution runs the work after the release. -/
theorem excluded_status {t : Trace} {r : Release} {p : Pending} (hr : r ∈ t.releases)
    (hp : p ∈ r.pending) (hb : badStatus p.status = true) :
    ∀ Q K g, Consistent t Q K g → g p.cb ≤ r.n :=
  fun _ _ _ h => h.status r hr p hp hb

/-- A command buffer that keeps the buffer bound (a stale binding, `useResource`) but whose work
does not read or write it: no use after the free. -/
theorem excluded_access {t : Trace} {r : Release} {p : Pending} (h : p.access = false) :
    ¬ UseAfterFree t r p := fun hu => by rw [hu.2.1] at h; cases h

/-- Real queues that put `x` on `c`'s queue, when the recorded ones allow it. -/
def joinQ (t : Trace) (ci xi : CB) (y : Nat) : Nat :=
  match t.cb y with
  | some yi => if yi.q = 0 then (if ci.q = 0 then xi.q else ci.q) else yi.q
  | none => if ci.q = 0 then xi.q else ci.q

theorem joinQ_agrees (t : Trace) (ci xi : CB) : Agrees t (joinQ t ci xi) := by
  intro y yi hy hq; simp [joinQ, hy, hq]

theorem joinQ_same {t : Trace} {c x : Nat} {ci xi : CB} (hc : t.cb c = some ci)
    (hx : t.cb x = some xi) (hs : sameQ ci xi = true) : joinQ t ci xi c = joinQ t ci xi x := by
  simp only [joinQ, hc, hx]
  by_cases h1 : ci.q = 0 <;> by_cases h2 : xi.q = 0 <;> simp_all [sameQ]

/-- `x` behind `c` on the joined queues, when `c`'s queue position is known. -/
theorem qbefore_join {t : Trace} {c x : Nat} {ci xi : CB} (hc : t.cb c = some ci)
    (hx : t.cb x = some xi) {j : Nat} (hj : ci.queued = some j) (hne : x ≠ c)
    (hd : downE c ci (x, xi) = true) : QBefore t (joinQ t ci xi) c x := by
  have hb : (x == c) = false := by simp [hne]
  rw [downE] at hd; simp only [hb, Bool.false_or, behind, Bool.and_eq_true] at hd
  obtain ⟨hs, hq⟩ := hd
  refine ⟨joinQ_same hc hx hs, ?_⟩
  cases hk : xi.queued with
  | none => simp [hk] at hq
  | some k => simp [hk, hj] at hq; exact ⟨ci, xi, j, k, hc, hx, hj, hk, hq⟩

private theorem joinQ_le_of_downE {t : Trace} {c x n : Nat} {ci xi : CB} {K : List Obs}
    {g : Nat → Nat} (hc : t.cb c = some ci) (hx : t.cb x = some xi) {j : Nat}
    (hj : ci.queued = some j) (hd : downE c ci (x, xi) = true)
    (h : Consistent t (joinQ t ci xi) K g) (hgx : g x ≤ n) : g c ≤ n := by
  by_cases hxc : x = c
  · subst hxc; exact hgx
  · exact Nat.le_trans (h.queue c x (qbefore_join hc hx hj hxc hd)) hgx

/-- **A command buffer `c` or behind it seen done** at or before the free: on real queues that
allow it, no execution runs `c`'s work after the free (when `c`'s queue position is known). -/
theorem excluded_seen {t : Trace} {c n x : Nat} {ci xi : CB} (hc : t.cb c = some ci)
    (hx : t.cb x = some xi) {j : Nat} (hj : ci.queued = some j) (hd : downE c ci (x, xi) = true)
    (hs : seenE (badReads t) n (x, xi) = true) :
    ∃ Q, Agrees t Q ∧ ∀ K g, Consistent t Q K g → g c ≤ n := by
  refine ⟨joinQ t ci xi, joinQ_agrees t ci xi, fun K g h => joinQ_le_of_downE hc hx hj hd h ?_⟩
  simp only [seenE, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, atOrBefore_iff] at hs
  rcases hs with (⟨m, hm, hle⟩ | ⟨m, hm, hle⟩) | ⟨⟨x', m⟩, hm, rfl, hle⟩
  · exact Nat.le_trans (h.host x xi m hx hm) hle
  · exact Nat.le_trans (h.complete x xi m hx hm) hle
  · obtain ⟨r, hr, p, hp, rfl, hb, rfl⟩ := mem_badReads.mp hm
    exact Nat.le_trans (h.status r hr p hp hb) hle

/-- **A signal in `c` or behind it** that alone explains an event value: if the program waited
for that value before the free (an admissible observation), no execution runs `c`'s work after
the free (on real queues that allow it, `c`'s queue position known). -/
theorem excluded_signal {t : Trace} {c n : Nat} {ci xi : CB} {s : Signal} (_hs : s ∈ t.signals)
    (hc : t.cb c = some ci) (hx : t.cb s.cb = some xi) {j : Nat} (hj : ci.queued = some j)
    (hd : downE c ci (s.cb, xi) = true)
    (hsole : ∀ s' ∈ t.signals, s'.ev = s.ev → s.v ≤ s'.v → s'.cb = s.cb)
    (hhost : ∀ h ∈ t.hostSets, h.ev = s.ev → s.v ≤ h.v → n < h.n) :
    ∃ Q, Agrees t Q ∧ (∀ o ∈ [Obs.event s.ev s.v n], Admissible t Q o) ∧
      ∀ g, Consistent t Q [Obs.event s.ev s.v n] g → g c ≤ n := by
  refine ⟨joinQ t ci xi, joinQ_agrees t ci xi, fun o ho => by simp at ho; subst ho; trivial,
    fun g h => joinQ_le_of_downE hc hx hj hd h ?_⟩
  rcases h.obs _ List.mem_cons_self with ⟨s', hs', he, hv, hle⟩ | ⟨h', hh, he, hv, hle⟩
  · rw [← hsole s' hs' he hv]; exact hle
  · have := hhost h' hh he hv; omega

/-! ## api-concurrent-use (the recorder's `enc_busy_in`) -/

/-- One encoder's lock: the thread holding it, and the threads inside one of its hooked methods
(holding the lock or waiting for it). -/
structure LState where
  holder : Option Nat
  inside : Nat → Bool

def upd (f : Nat → Bool) (t : Nat) (b : Bool) : Nat → Bool := fun u => if u = t then b else f u

/-- A step; the label is `some t` when the recorder writes a "concurrent" event for thread `t`.
A thread enters only from outside the encoder's methods (the recorder's `outer`). -/
inductive LStep : LState → Option Nat → LState → Prop
  | enterFree (s : LState) (t : Nat) : s.inside t = false → s.holder = none →
      LStep s none ⟨some t, upd s.inside t true⟩
  | enterBusy (s : LState) (t h : Nat) : s.inside t = false → s.holder = some h →
      LStep s (some t) ⟨some h, upd s.inside t true⟩
  | acquire (s : LState) (t : Nat) : s.inside t = true → s.holder = none →
      LStep s none ⟨some t, s.inside⟩
  | leave (s : LState) (t : Nat) : s.holder = some t → LStep s none ⟨none, upd s.inside t false⟩

inductive LReach : LState → Prop
  | init : LReach ⟨none, fun _ => false⟩
  | step {s s' : LState} {l : Option Nat} : LReach s → LStep s l s' → LReach s'

theorem holder_inside : ∀ {s : LState}, LReach s → ∀ h, s.holder = some h → s.inside h = true := by
  intro s hs
  induction hs with
  | init => intro h hh; cases hh
  | step _ st ih =>
    intro h hh
    cases st with
    | enterFree t _ _ => cases hh; simp [upd]
    | enterBusy t h' _ hho =>
      cases hh; simp only [upd]
      split
      · rfl
      · exact ih h hho
    | acquire t hin _ => cases hh; exact hin
    | leave => cases hh

/-- **A "concurrent" event means two threads inside the encoder at once**: the thread it names
and the one holding the lock, which differ. -/
theorem concurrent_sound {s s' : LState} {t : Nat} (hr : LReach s) (h : LStep s (some t) s') :
    ∃ h', h' ≠ t ∧ s.holder = some h' ∧ s'.inside h' = true ∧ s'.inside t = true := by
  cases h with
  | enterBusy _ h' hout hho =>
    have hin := holder_inside hr h' hho
    have hne : h' ≠ t := by rintro rfl; rw [hin] at hout; cases hout
    exact ⟨h', hne, hho, by simp [upd, hne, hin], by simp [upd]⟩

/-! ## Residency (`apicheck.promote_residency`) -/

/-- Scope at which a residency call makes resources resident:
* `enc e`: encoder-local (`useResource` / `useHeap` / binding on encoder `e`);
* `cb c`: command-buffer-scoped residency set (`MTLCommandBuffer.useResidencySet:`);
* `queue q`: queue-scoped residency set (`MTLCommandQueue.addResidencySet:`);
* `global`: device-wide `MTLResidencySet.requestResidency`. -/
inductive ResScope where
  | enc (e : Nat)
  | cb (c : Nat)
  | queue (q : Nat)
  | global
  deriving DecidableEq, Repr

/-- Whether a residency call of scope `s` applies to a launch on encoder `e` of command buffer `cbId`
on queue `qId` (`qId = 0`: queue unknown / Metal 4, where any queue residency set may apply). -/
def ResScope.applies (e cbId qId : Nat) : ResScope → Prop
  | .enc e' => e' = e
  | .cb c' => c' = cbId
  | .queue q' => qId = 0 ∨ q' = qId
  | .global => True

/-- A call that may make resources resident at scope `scope`, at position `n`. -/
structure ResCall where
  n : Nat
  scope : ResScope
  sel : String
  hooked : Bool
  res : List Nat

/-- Metal makes `r` resident for a launch on `(e, cbId, qId)`: any call whose scope applies to the
launch (before or after the launch: pass/CB/queue residency holds for the launch). -/
def TrulyResident (calls : List ResCall) (e cbId qId r : Nat) : Prop :=
  ∃ c ∈ calls, r ∈ c.res ∧ c.scope.applies e cbId qId

/-- What the recorder counts as resident for a launch at `launch` on `(e, cbId, qId)` (the
interpreter's "resident" set, matching `interpose.m:residency()`): hooked calls applying to
`(e, cbId, qId)` that took effect before the launch. -/
def RecordedResident (calls : List ResCall) (e cbId qId launch r : Nat) : Prop :=
  ∃ c ∈ calls, c.hooked = true ∧ r ∈ c.res ∧ c.scope.applies e cbId qId ∧ c.n < launch

/-- The recorder's census and late-residency note describe `calls` (and A-RES). -/
structure Faithful (calls : List ResCall) (census : Option (Bool × List String)) (late : Bool)
    (e cbId qId launch : Nat) : Prop where
  words : ∀ c ∈ calls, c.res ≠ [] → hasResWord c.sel = true
  census : ∀ sels, census = some (true, sels) → ∀ c ∈ calls, c.hooked = false → c.sel ∈ sels
  late : late = false → ∀ c ∈ calls, c.hooked = true → c.scope.applies e cbId qId → c.n < launch

/-- **Complete residency information is exact**: every resource Metal made resident for the
launch (whether via encoder, command buffer, queue, or global residency set) is one the recorder
counted, so one it did not count was not resident. -/
theorem residency_complete {calls : List ResCall} {census : Option (Bool × List String)}
    {late : Bool} {e cbId qId launch r : Nat} (hw : resWhy census late = .complete)
    (hf : Faithful calls census late e cbId qId launch) (ht : TrulyResident calls e cbId qId r) :
    RecordedResident calls e cbId qId launch r := by
  obtain ⟨c, hc, hr, happ⟩ := ht
  rcases census with _ | ⟨_ | _, sels⟩ <;> simp only [resWhy] at hw
  · cases hw
  · cases hw
  · split at hw
    · cases hw
    · rename_i hany
      split at hw
      · cases hw
      · rename_i hlate
        have hres : c.res ≠ [] := fun h => by rw [h] at hr; cases hr
        have hhook : c.hooked = true := by
          cases hh : c.hooked
          · exact absurd (List.any_eq_true.mpr ⟨c.sel, hf.census sels rfl c hc hh, hf.words c hc hres⟩) hany
          · rfl
        exact ⟨c, hc, hhook, hr, happ, hf.late (by simpa using hlate) c hc hhook happ⟩

end AIRLean.ApiRules
