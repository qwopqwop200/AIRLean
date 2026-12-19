import AIRLean.Model.Phases

/-!
# Communication inside a SIMD group across collectives (`phases_refine`)

`Phases.lean` checks every pair of distinct threads, lanes of one SIMD group included, against
the footprints of the whole barrier interval (`RaceFree`). The interpreter is weaker: a pair of
lanes of one SIMD group whose accesses are separated by a collective or a `simdgroup_barrier`
that both lanes executed (`Machine.rec` stores the SIMD group's phase counter `sg_phase` with
each access; `Machine._conflict` skips such pairs). This file proves that weaker check sound in
the `Phases.lean` model.

## Why it holds
A collective of group `g` fires only when every lane of `g` waits at it or has returned
(`WStep.coll`). So while a lane is running, every lane of its group that has not returned has
taken part in exactly as many collectives as it has (`GInv`): its *phase* (the number of
collectives in its history) is the group's. An access at phase `n` of one lane therefore
happens before every access at a phase `n' > n` of another lane of the group, in every
execution. No lock-step assumption is needed for this: the model's collective is a
synchronisation of the SIMD group. (`simdgroup_barrier` is a collective with an ignored result.)

## Theorems
* `PhaseRaceFree` — the interpreter's check: if a thread writes an address at phase `n` and
  another thread reads or writes it at phase `n'`, the two are lanes of one SIMD group and
  `n ≠ n'`. `phaseRaceFree_of_raceFree`: it is implied by `RaceFree`.
* `epoch_det_sg` — `epoch_det` with `PhaseRaceFree` in place of `RaceFree`: a recorded execution
  of a barrier interval that ends stopped and passes `PhaseRaceFree` determines the final
  thread states and memory of every execution of the interval that ends stopped.
* `phased_det_sg` — `phased_det` with `PhaseRaceFree`.

## Proof
`MemInvP`: memory holds the start value of every address nobody has written yet, and otherwise
the private view of the lane whose write has the highest phase (unique: two writers of one
address at one phase would fail the check). `value_at_read`: when a lane reads, every write of
a lower phase has happened, none of a higher phase has, and another lane's write at the same
phase would fail the check; so the value read is fixed by the lane's position in its history.
`trackP` then follows `Phases.track`.

## What the interpreter must do
The conditions of `Phases.lean`, with `PhaseRaceFree` as the race check. The model covers
collectives that every live lane of the group takes part in; it gets stuck at a collective that
only some lanes execute (the others wait elsewhere or, on the GPU, have not yet run their arm).
So the interpreter skips a same-SIMD-group pair only if a collective between the accesses
included **both** lanes (`TGState.sg_ordered`, recorded by `TGState.next_phase`); for a
collective of a subset of the lanes that rests on A-SIMD's issue order (`Simd.lean`), not on
this file.
-/

namespace AIRLean.SimdPhases
open AIRLean.Epoch AIRLean.Phases

set_option linter.unusedSectionVars false

universe u
variable {σ α V ι T C R G : Type u}

/-- The phase of a (newest-first) history: the number of collectives in it. -/
def ph (h : List (Ev V T C ι)) : Nat := (colls h).length

theorem ph_le {h h' : List (Ev V T C ι)} (hs : h <:+ h') : ph h ≤ ph h' :=
  (List.IsSuffix.filterMap _ hs).length_le

section Defs
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable (S0 : ι → σ) (m0 : α → V)

/-- Thread `i` with history `h` wrote `a` at phase `n`. -/
def WrAt (i : ι) (h : List (Ev V T C ι)) (a : α) (n : Nat) : Prop :=
  ∃ q e p s mi v nx, h = q ++ e :: p ∧ replay K i (S0 i, m0) p = some (s, mi) ∧
    K.step s = .wr a v nx ∧ ph p = n

/-- Thread `i` with history `h` read `a` at phase `n`. -/
def RdAt (i : ι) (h : List (Ev V T C ι)) (a : α) (n : Nat) : Prop :=
  ∃ q e p s mi k, h = q ++ e :: p ∧ replay K i (S0 i, m0) p = some (s, mi) ∧
    K.step s = .rd a k ∧ ph p = n

/-- The interpreter's race check: a conflicting pair is allowed only between two lanes of one
SIMD group at different phases. -/
def PhaseRaceFree (H : ι → List (Ev V T C ι)) : Prop :=
  ∀ i ∈ K.ids, ∀ j ∈ K.ids, i ≠ j → ∀ a n n', WrAt K S0 m0 i (H i) a n →
    (RdAt K S0 m0 j (H j) a n' ∨ WrAt K S0 m0 j (H j) a n') → K.gid i = K.gid j ∧ n ≠ n'

/-- Memory invariant: an address nobody has written holds its start value; otherwise it holds
the private view of a writer whose write has the highest phase. -/
def MemInvP (x : XCfg σ α V T C ι) : Prop :=
  (∀ a, (∀ j ∈ K.ids, ∀ n, ¬ WrAt K S0 m0 j (x.H j) a n) → x.m a = m0 a) ∧
  (∀ a, ∀ j ∈ K.ids, ∀ n mj, WrAt K S0 m0 j (x.H j) a n →
    (∀ k ∈ K.ids, ∀ n', WrAt K S0 m0 k (x.H k) a n' → n' ≤ n) →
    replay K j (S0 j, m0) (x.H j) = some (x.S j, mj) → x.m a = mj a)

end Defs

section Lemmas
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable {S0 : ι → σ} {m0 : α → V}

theorem phaseRaceFree_of_raceFree {H : ι → List (Ev V T C ι)} (h : RaceFree K S0 m0 H) :
    PhaseRaceFree K S0 m0 H := by
  intro i hi j hj hij a n n' hw hj'
  obtain ⟨q, e, p, s, mi, v, nx, h1, h2, h3, _⟩ := hw
  obtain ⟨hnr, hnw⟩ := h i hi j hj hij a ⟨q, e, p, s, mi, v, nx, h1, h2, h3⟩
  rcases hj' with ⟨q', e', p', s', mi', k, h1', h2', h3', _⟩ | ⟨q', e', p', s', mi', v', nx', h1', h2', h3', _⟩
  · exact absurd ⟨q', e', p', s', mi', k, h1', h2', h3'⟩ hnr
  · exact absurd ⟨q', e', p', s', mi', v', nx', h1', h2', h3'⟩ hnw

theorem wrAt_le {i : ι} {h : List (Ev V T C ι)} {a : α} {n : Nat}
    (hw : WrAt K S0 m0 i h a n) : n ≤ ph h := by
  obtain ⟨q, e, p, _, _, _, _, rfl, _, _, rfl⟩ := hw
  exact ph_le ((List.suffix_cons e p).trans (List.suffix_append q _))

theorem wrAt_mono {i : ι} {h h' : List (Ev V T C ι)} {a : α} {n : Nat}
    (hw : WrAt K S0 m0 i h a n) (hs : h <:+ h') : WrAt K S0 m0 i h' a n := by
  obtain ⟨q, e, p, s, mi, v, nx, rfl, h2, h3, h4⟩ := hw
  obtain ⟨r, rfl⟩ := hs
  exact ⟨r ++ q, e, p, s, mi, v, nx, by simp, h2, h3, h4⟩

theorem rdAt_mono {i : ι} {h h' : List (Ev V T C ι)} {a : α} {n : Nat}
    (hw : RdAt K S0 m0 i h a n) (hs : h <:+ h') : RdAt K S0 m0 i h' a n := by
  obtain ⟨q, e, p, s, mi, k, rfl, h2, h3, h4⟩ := hw
  obtain ⟨r, rfl⟩ := hs
  exact ⟨r ++ q, e, p, s, mi, k, by simp, h2, h3, h4⟩

/-- A write in a history extended by one event is an old write or the new event. -/
theorem wrAt_cons {i : ι} {h : List (Ev V T C ι)} {e : Ev V T C ι} {s : σ} {mi : α → V}
    (hrep : replay K i (S0 i, m0) h = some (s, mi)) {a : α} {n : Nat}
    (hw : WrAt K S0 m0 i (e :: h) a n) :
    WrAt K S0 m0 i h a n ∨ ((∃ v nx, K.step s = .wr a v nx) ∧ n = ph h) := by
  obtain ⟨q, e', p, s', mi', v, nx, h1, h2, h3, h4⟩ := hw
  rcases cons_eq_append_cons h1 with ⟨_, _, rfl⟩ | ⟨q', _, h1'⟩
  · rw [hrep] at h2; cases h2
    exact Or.inr ⟨⟨v, nx, h3⟩, h4.symm⟩
  · exact Or.inl ⟨q', e', p, s', mi', v, nx, h1', h2, h3, h4⟩

/-- A non-returned lane has the highest phase of its group. -/
theorem ph_le_live {x : XCfg σ α V T C ι} (hG : GInv K x) {i k : ι} (hi : i ∈ K.ids)
    (hk : k ∈ K.ids) (hg : K.gid k = K.gid i) (hlive : K.step (x.S i) ≠ .halt) :
    ph (x.H k) ≤ ph (x.H i) := by
  obtain ⟨L, hL, _⟩ := hG (K.gid i)
  obtain ⟨pi, hpi, hori, _⟩ := hL i hi rfl
  obtain ⟨pk, hpk, _, _⟩ := hL k hk hg
  have : pi = [] := hori.resolve_right hlive
  subst this
  have h := congrArg List.length (hpk.symm.trans hpi)
  simp only [List.length_append, List.nil_append] at h
  unfold ph; omega

/-- A lane of the group of a running lane at phase `p` has done all its events of phases
below `p`. -/
theorem phase_closed {c x : XCfg σ α V T C ι} (hWc : Wf K S0 m0 c) (hWx : Wf K S0 m0 x)
    (hG : GInv K x) {i k : ι} (hi : i ∈ K.ids) (hk : k ∈ K.ids) (hg : K.gid k = K.gid i)
    (hlive : K.step (x.S i) ≠ .halt) (hsuf : x.H k <:+ c.H k)
    {q : List (Ev V T C ι)} {e : Ev V T C ι} {p : List (Ev V T C ι)}
    (hc : c.H k = q ++ e :: p) (hp : ph p < ph (x.H i)) : e :: p <:+ x.H k := by
  obtain ⟨⟨mk, hrep⟩, _⟩ := hWx k hk
  by_cases hhalt : K.step (x.S k) = .halt
  · have := stopped_eq K hWc hk hsuf hrep (Or.inl hhalt)
    rw [← this, hc]; exact List.suffix_append q _
  · have heq : ph (x.H k) = ph (x.H i) :=
      Nat.le_antisymm (ph_le_live K hG hi hk hg hlive) (ph_le_live K hG hk hi hg.symm hhalt)
    have hep : e :: p <:+ c.H k := hc ▸ List.suffix_append q _
    by_cases hlen : (x.H k).length ≤ p.length
    · have hpc : p <:+ c.H k := (List.suffix_cons e p).trans hep
      have := ph_le (List.suffix_of_suffix_length_le hsuf hpc hlen)
      omega
    · exact List.suffix_of_suffix_length_le hep hsuf (by simp; omega)

/-- If a longer history's private view differs at `a`, the extra events write `a`. -/
theorem view_extend {i : ι} {h : List (Ev V T C ι)} {s1 : σ} {m1 : α → V}
    (h1 : replay K i (S0 i, m0) h = some (s1, m1)) {a : α} :
    ∀ {q : List (Ev V T C ι)} {s2 : σ} {m2 : α → V},
      replay K i (S0 i, m0) (q ++ h) = some (s2, m2) → m2 a ≠ m1 a →
      ∃ n, WrAt K S0 m0 i (q ++ h) a n ∧ ph h ≤ n := by
  intro q
  induction q with
  | nil => intro s2 m2 h2 hne; rw [List.nil_append, h1] at h2; cases h2; exact absurd rfl hne
  | cons e q ih =>
    intro s2 m2 h2 hne
    rw [List.cons_append, replay_cons] at h2
    cases hq : replay K i (S0 i, m0) (q ++ h) with
    | none => rw [hq] at h2; cases h2
    | some y =>
      obtain ⟨s', m'⟩ := y
      rw [hq] at h2
      by_cases hm : m' a = m1 a
      · simp only [Option.bind_some] at h2
        cases hst : K.step s' with
        | wr b v nx =>
          obtain ⟨rfl, hy⟩ := rstep_wr K hst h2
          have hm2 : m2 = upd m' b v := (Prod.mk.inj hy).2
          subst hm2
          by_cases hba : b = a
          · subst hba
            exact ⟨ph (q ++ h), ⟨[], .wr, q ++ h, s', m', v, nx, rfl, hq, hst, rfl⟩,
              ph_le (List.suffix_append q h)⟩
          · simp [upd_other _ _ (Ne.symm hba)] at hne; exact absurd hm hne
        | rd b k =>
          obtain ⟨_, _, hy⟩ := rstep_rd K hst h2
          cases hy; exact absurd hm hne
        | coll t c k =>
          obtain ⟨_, _, hy⟩ := rstep_coll K hst h2
          cases hy; exact absurd hm hne
        | bar t n => simp [rstep_stopped K (Or.inr ⟨t, n, hst⟩)] at h2
        | halt => simp [rstep_stopped K (Or.inl hst)] at h2
      · obtain ⟨n, hw, hn⟩ := ih hq hm
        exact ⟨n, wrAt_mono K hw (List.suffix_cons e _), hn⟩

/-- The largest natural number below a bound with a property. -/
theorem exists_max (P : Nat → Prop) :
    ∀ B, (∃ n, P n) → (∀ n, P n → n ≤ B) → ∃ n, P n ∧ ∀ m, P m → m ≤ n := by
  intro B
  induction B with
  | zero => intro ⟨n, hn⟩ hb; exact ⟨n, hn, fun m hm => by have := hb m hm; have := hb n hn; omega⟩
  | succ B ih =>
    intro hex hb
    by_cases h : P (B + 1)
    · exact ⟨B + 1, h, hb⟩
    · exact ih hex (fun n hn => by
        have := hb n hn
        rcases Nat.lt_or_ge n (B + 1) with h' | h'
        · omega
        · have : n = B + 1 := by omega
          subst this; exact absurd hn h)

theorem le_sum {f : ι → Nat} : ∀ {l : List ι} {k : ι}, k ∈ l → f k ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil => intro k hk; cases hk
  | cons x l ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · simp
    · have := ih hk; simp; omega

end Lemmas

/-! ## The memory invariant along executions whose histories follow a reference -/

section Inv
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable {S0 : ι → σ} {m0 : α → V}

theorem memInvP_start : MemInvP K S0 m0 (XCfg.start S0 m0 : XCfg σ α V T C ι) := by
  refine ⟨fun _ _ => rfl, fun a j _ n mj hw => ?_⟩
  obtain ⟨q, e, p, _, _, _, _, h1, _⟩ := hw
  simp [XCfg.start] at h1

theorem memInvP_step {Hc : ι → List (Ev V T C ι)} (hrf : PhaseRaceFree K S0 m0 Hc)
    {y z : XCfg σ α V T C ι} (hWy : Wf K S0 m0 y) (hGy : GInv K y) (hs : XStep K y z)
    (hsuf : ∀ i ∈ K.ids, z.H i <:+ Hc i) (hm : MemInvP K S0 m0 y) : MemInvP K S0 m0 z := by
  obtain ⟨hfree, hlast⟩ := hm
  cases hs with
  | @rd S m H i a k hi hst =>
    obtain ⟨⟨mi, hrep⟩, _⟩ := hWy i hi
    -- writes of the new histories are the old ones
    have hW : ∀ j ∈ K.ids, ∀ b n, WrAt K S0 m0 j (upd H i (.rd (m a) :: H i) j) b n →
        WrAt K S0 m0 j (H j) b n := by
      intro j _ b n hw
      by_cases hji : j = i
      · subst hji
        simp only [upd_same] at hw
        rcases wrAt_cons K hrep hw with h | ⟨⟨v, nx, h⟩, _⟩
        · exact h
        · rw [hst] at h; cases h
      · simpa [upd, hji] using hw
    refine ⟨fun b hb => hfree b (fun j hj n h => hb j hj n (by
        by_cases hji : j = i
        · subst hji; simp only [upd_same]; exact wrAt_mono K h (List.suffix_cons _ _)
        · simpa [upd, hji] using h)), fun b j hj n mj hw hmax hrj => ?_⟩
    refine hlast b j hj n mj (hW j hj b n hw) (fun k hk n' hk' => hmax k hk n' ?_) ?_
    · by_cases hki : k = i
      · subst hki; simp only [upd_same]; exact wrAt_mono K hk' (List.suffix_cons _ _)
      · simpa [upd, hki] using hk'
    · by_cases hji : j = i
      · subst hji
        simp only [upd_same, replay_cons, hrep, Option.bind_some, rstep, hst] at hrj
        cases hrj; exact hrep
      · simpa [upd, hji] using hrj
  | @wr S m H i a v nx hi hst =>
    obtain ⟨⟨mi, hrep⟩, _⟩ := hWy i hi
    have hlive : K.step (S i) ≠ .halt := by rw [hst]; exact fun h => by cases h
    have hWi : WrAt K S0 m0 i (Hc i) a (ph (H i)) := by
      have := hsuf i hi; simp only [upd_same] at this
      exact wrAt_mono K ⟨[], .wr, H i, S i, mi, v, nx, rfl, hrep, hst, rfl⟩ this
    -- every other thread's write to `a` has a lower phase
    have hlow : ∀ k ∈ K.ids, k ≠ i → ∀ n', WrAt K S0 m0 k (H k) a n' → n' < ph (H i) := by
      intro k hk hki n' hw
      have hsk : H k <:+ Hc k := by have := hsuf k hk; simpa [upd, hki] using this
      obtain ⟨hg, hne⟩ := hrf i hi k hk (Ne.symm hki) a _ n' hWi
        (Or.inr (wrAt_mono K hw hsk))
      have h1 : n' ≤ ph (H k) := wrAt_le K hw
      have h2 : ph (H k) ≤ ph (H i) := ph_le_live K hGy hi hk hg.symm hlive
      omega
    have hW : ∀ j ∈ K.ids, ∀ b n, WrAt K S0 m0 j (upd H i (.wr :: H i) j) b n →
        WrAt K S0 m0 j (H j) b n ∨ (j = i ∧ b = a ∧ n = ph (H i)) := by
      intro j _ b n hw
      by_cases hji : j = i
      · subst hji
        simp only [upd_same] at hw
        rcases wrAt_cons K hrep hw with h | ⟨⟨v', nx', h⟩, hn⟩
        · exact Or.inl h
        · rw [hst] at h; cases h; exact Or.inr ⟨rfl, rfl, hn⟩
      · left; simpa [upd, hji] using hw
    refine ⟨fun b hb => ?_, fun b j hj n mj hw hmax hrj => ?_⟩
    · by_cases hba : b = a
      · subst hba
        exact absurd (by simp only [upd_same]; exact ⟨[], .wr, H i, S i, mi, v, nx, rfl, hrep,
          hst, rfl⟩) (hb i hi (ph (H i)))
      · show upd m a v b = m0 b
        rw [upd_other _ _ hba]
        exact hfree b (fun j hj n h => hb j hj n (by
          by_cases hji : j = i
          · subst hji; simp only [upd_same]; exact wrAt_mono K h (List.suffix_cons _ _)
          · simpa [upd, hji] using h))
    · have hrj' : replay K j (S0 j, m0) (upd H i (.wr :: H i) j) = some (upd S i nx j, mj) :=
        hrj
      by_cases hji : j = i
      · subst hji
        simp only [upd_same, replay_cons, hrep, Option.bind_some, rstep, hst] at hrj'
        cases hrj'
        by_cases hba : b = a
        · subst hba; simp
        · dsimp only; rw [upd_other _ _ hba, upd_other _ _ hba]
          rcases hW j hj b n hw with h | ⟨_, h, _⟩
          · refine hlast b j hj n mi h (fun k hk n' hk' => hmax k hk n' ?_) hrep
            by_cases hkj : k = j
            · subst hkj; simp only [upd_same]; exact wrAt_mono K hk' (List.suffix_cons _ _)
            · simpa [upd, hkj] using hk'
          · exact absurd h hba
      · have hwj : WrAt K S0 m0 j (H j) b n := by
          rcases hW j hj b n hw with h | ⟨h, _⟩
          · exact h
          · exact absurd h hji
        by_cases hba : b = a
        · subst hba
          have h1 := hlow j hj hji n hwj
          have h2 := hmax i hi (ph (H i)) (by simp only [upd_same]; exact ⟨[], .wr, H i, S i, mi,
            v, nx, rfl, hrep, hst, rfl⟩)
          omega
        · dsimp only; rw [upd_other _ _ hba]
          refine hlast b j hj n mj hwj (fun k hk n' hk' => hmax k hk n' ?_) (by simpa [upd, hji]
            using hrj')
          by_cases hki : k = i
          · subst hki; simp only [upd_same]; exact wrAt_mono K hk' (List.suffix_cons _ _)
          · simpa [upd, hki] using hk'
  | @coll S m H g t hex hall =>
    -- histories gain collective events only; views and memory do not change
    have hH : ∀ j ∈ K.ids, (∃ q, fireH K S H g t j = q ++ H j ∧
        ∀ mj, replay K j (S0 j, m0) (H j) = some (S j, mj) →
          replay K j (S0 j, m0) (fireH K S H g t j) = some (fire K S g t j, mj)) ∧
        ∀ b n, WrAt K S0 m0 j (fireH K S H g t j) b n → WrAt K S0 m0 j (H j) b n := by
      intro j hj
      cases hp : part K S g j with
      | none =>
        simp only [fireH_of_none K hp, fire_of_none K hp]
        exact ⟨⟨[], rfl, fun _ h => h⟩, fun _ _ h => h⟩
      | some cj =>
        obtain ⟨_, hg, t', k, hstj⟩ := part_eq_some K hp
        simp only [fireH_of_some K hp, fire_of_coll K hj hg hstj]
        obtain ⟨⟨mj, hrep⟩, _⟩ := hWy j hj
        refine ⟨⟨[.coll (t, part K S g)], rfl, fun mj' h => ?_⟩, fun b n hw => ?_⟩
        · rw [hrep] at h; cases h
          simp [replay_cons, hrep, rstep, hstj]
        · rcases wrAt_cons K hrep hw with h | ⟨⟨v, nx, h⟩, _⟩
          · exact h
          · rw [hstj] at h; cases h
    refine ⟨fun b hb => hfree b (fun j hj n h => hb j hj n ?_), fun b j hj n mj hw hmax hrj => ?_⟩
    · obtain ⟨⟨q, hq, _⟩, _⟩ := hH j hj
      show WrAt K S0 m0 j (fireH K S H g t j) b n
      rw [hq]; exact wrAt_mono K h (List.suffix_append q _)
    · obtain ⟨⟨mj', hrep⟩, _⟩ := hWy j hj
      obtain ⟨⟨_, _, hrep'⟩, hWj⟩ := hH j hj
      have : mj = mj' := by
        have h1 := hrep' mj' hrep
        have h2 : replay K j (S0 j, m0) (fireH K S H g t j) = some (fire K S g t j, mj) := hrj
        rw [h1] at h2; cases h2; rfl
      subst this
      refine hlast b j hj n mj (hWj b n hw) (fun k hk n' hk' => hmax k hk n' ?_) hrep
      obtain ⟨⟨q, hq, _⟩, _⟩ := hH k hk
      show WrAt K S0 m0 k (fireH K S H g t k) b n'
      rw [hq]; exact wrAt_mono K hk' (List.suffix_append q _)

end Inv

/-! ## Reads see the reference values -/

section Track
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable {S0 : ι → σ} {m0 : α → V}

/-- A configuration that follows the reference `c`: reachable, its histories prefixes of
`c`'s, and the memory invariant holds. -/
def Follows (S0 : ι → σ) (m0 : α → V) (c x : XCfg σ α V T C ι) : Prop :=
  XStar K (XCfg.start S0 m0) x ∧ (∀ i ∈ K.ids, x.H i <:+ c.H i) ∧ MemInvP K S0 m0 x

/-- If a write of thread `j` with the highest phase is done in `x`, memory holds `j`'s view. -/
theorem mem_of_max {x : XCfg σ α V T C ι} (hm : MemInvP K S0 m0 x) {a : α} {j : ι}
    (hj : j ∈ K.ids) {n : Nat} (hw : WrAt K S0 m0 j (x.H j) a n)
    (hmax : ∀ k ∈ K.ids, ∀ n', WrAt K S0 m0 k (x.H k) a n' → n' ≤ n) {mj : α → V}
    (hrep : replay K j (S0 j, m0) (x.H j) = some (x.S j, mj)) : x.m a = mj a :=
  hm.2 a j hj n mj hw hmax hrep

/-- One direction of the view comparison in `value_at_read`. -/
theorem view_same {c x y : XCfg σ α V T C ι} (hWc : Wf K S0 m0 c) (hGx : GInv K x) {i j : ι} (hi : i ∈ K.ids) (hj : j ∈ K.ids) (hg : K.gid j = K.gid i)
    (hlive : K.step (x.S i) ≠ .halt) (hxc : x.H j <:+ c.H j) (hxy : x.H j <:+ y.H j)
    (hyc : y.H j <:+ c.H j) {a : α}
    (hlow : ∀ n, WrAt K S0 m0 j (y.H j) a n → n < ph (x.H i))
    {mx my : α → V} (hrx : replay K j (S0 j, m0) (x.H j) = some (x.S j, mx))
    (hry : replay K j (S0 j, m0) (y.H j) = some (y.S j, my)) : mx a = my a := by
  by_cases hhalt : K.step (x.S j) = .halt
  · have h1 := stopped_eq K hWc hj hxc hrx (Or.inl hhalt)
    have hyx : y.H j <:+ x.H j := h1 ▸ hyc
    have : y.H j = x.H j := hyx.eq_of_length (Nat.le_antisymm hyx.length_le hxy.length_le)
    rw [this, hrx] at hry; exact congrFun (Prod.mk.inj (Option.some.inj hry)).2 a
  · have heq : ph (x.H j) = ph (x.H i) :=
      Nat.le_antisymm (ph_le_live K hGx hi hj hg hlive) (ph_le_live K hGx hj hi hg.symm hhalt)
    obtain ⟨q, hq⟩ := hxy
    rw [← hq] at hry
    by_cases hne : my a = mx a
    · exact hne.symm
    · obtain ⟨n, hw, hn⟩ := view_extend K hrx hry hne
      have := hlow n (hq ▸ hw)
      omega

/-- **The value a read returns is fixed by the reader's position.** Two configurations that
follow the reference `c` (stopped, passing `PhaseRaceFree`), in which thread `i` has the same
history and is about to read `a`, hold the same value at `a`. -/
theorem value_at_read {c x y : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S) (hrf : PhaseRaceFree K S0 m0 c.H)
    (hx : Follows K S0 m0 c x) (hy : Follows K S0 m0 c y) {i : ι} (hi : i ∈ K.ids) (hxy : x.H i = y.H i)
    {a : α} {k : V → σ} (hst : K.step (x.S i) = .rd a k) : x.m a = y.m a := by
  obtain ⟨hWc, _⟩ := xstar_inv K S0 m0 hc
  obtain ⟨hxr, hxs, hxm⟩ := hx
  obtain ⟨hyr, hys, hym⟩ := hy
  obtain ⟨hWx, hGx⟩ := xstar_inv K S0 m0 hxr
  obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hyr
  obtain ⟨⟨mx, hrx⟩, _⟩ := hWx i hi
  obtain ⟨⟨my, hry⟩, _⟩ := hWy i hi
  have hSi : y.S i = x.S i := by
    rw [← hxy, hrx] at hry; exact (Prod.mk.inj (Option.some.inj hry)).1.symm
  have hlx : K.step (x.S i) ≠ .halt := by rw [hst]; exact fun h => by cases h
  have hly : K.step (y.S i) ≠ .halt := hSi ▸ hlx
  -- the read is in the reference history, at phase `p`
  obtain ⟨q0, e0, _, hce, _⟩ := next_ev K hWc hcs hi (hxs i hi) hrx (by simp [hst])
  have hRd : RdAt K S0 m0 i (c.H i) a (ph (x.H i)) := ⟨q0, e0, x.H i, x.S i, mx, k, hce, hrx, hst, rfl⟩
  have hpy : ph (y.H i) = ph (x.H i) := by rw [hxy]
  -- in both configurations, another thread's writes to `a` have phases below `p`
  have hother : ∀ z : XCfg σ α V T C ι, GInv K z → (∀ j ∈ K.ids, z.H j <:+ c.H j) →
      K.step (z.S i) ≠ .halt → ph (z.H i) = ph (x.H i) →
      ∀ j ∈ K.ids, j ≠ i → ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i) ∧
        K.gid j = K.gid i := by
    intro z hGz hzs hlz hpz j hj hji n hw
    obtain ⟨hg, hne⟩ := hrf j hj i hi hji a n _ (wrAt_mono K hw (hzs j hj)) (Or.inl hRd)
    have h1 := wrAt_le K hw
    have h2 := ph_le_live K hGz hi hj hg hlz
    exact ⟨by omega, hg⟩
  have hox := hother x hGx hxs hlx rfl
  have hoy := hother y hGy hys hly hpy
  by_cases hA : WrAt K S0 m0 i (x.H i) a (ph (x.H i))
  · -- `i` already wrote `a` in this phase: memory holds its view in both
    have hmax : ∀ z : XCfg σ α V T C ι, z.H i = x.H i →
        (∀ j ∈ K.ids, j ≠ i → ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i) ∧
          K.gid j = K.gid i) →
        ∀ j ∈ K.ids, ∀ n', WrAt K S0 m0 j (z.H j) a n' → n' ≤ ph (x.H i) := by
      intro z hz ho j hj n' hw
      by_cases hji : j = i
      · subst hji; rw [hz] at hw; exact wrAt_le K hw
      · exact Nat.le_of_lt (ho j hj hji n' hw).1
    rw [mem_of_max K hxm hi hA (hmax x rfl hox) hrx,
      mem_of_max K hym hi (hxy ▸ hA) (hmax y hxy.symm hoy) hry]
    rw [← hxy, hrx] at hry; exact congrFun (Prod.mk.inj (Option.some.inj hry)).2 a
  · -- every done write has a phase below `p`
    have hbelow : ∀ z : XCfg σ α V T C ι, z.H i = x.H i →
        (∀ j ∈ K.ids, j ≠ i → ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i) ∧
          K.gid j = K.gid i) →
        ∀ j ∈ K.ids, ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i) := by
      intro z hz ho j hj n hw
      by_cases hji : j = i
      · subst hji; rw [hz] at hw
        have := wrAt_le K hw
        rcases Nat.lt_or_ge n (ph (x.H j)) with h | h
        · exact h
        · exact absurd (show WrAt K S0 m0 j (x.H j) a (ph (x.H j)) by
            have : n = ph (x.H j) := by omega
            exact this ▸ hw) hA
      · exact (ho j hj hji n hw).1
    have hbx := hbelow x rfl hox
    have hby := hbelow y hxy.symm hoy
    -- the reference writes of phase below `p`
    let P : Nat → Prop := fun n => n < ph (x.H i) ∧ ∃ j ∈ K.ids, WrAt K S0 m0 j (c.H j) a n
    by_cases hex : ∃ n, P n
    · obtain ⟨n, ⟨hn, j, hj, hwj⟩, hmaxP⟩ := exists_max P (ph (x.H i)) hex
        (fun n hn => Nat.le_of_lt hn.1)
      -- the writer at the highest phase below `p` is a lane of `i`'s group (or `i`)
      have hgj : K.gid j = K.gid i := by
        by_cases hji : j = i
        · rw [hji]
        · exact (hrf j hj i hi hji a n _ hwj (Or.inl hRd)).1
      -- its write is done in both configurations
      have hdone : ∀ z : XCfg σ α V T C ι, Wf K S0 m0 z → GInv K z →
          (∀ j ∈ K.ids, z.H j <:+ c.H j) → K.step (z.S i) ≠ .halt →
          ph (z.H i) = ph (x.H i) → WrAt K S0 m0 j (z.H j) a n := by
        intro z hWz hGz hzs hlz hpz
        obtain ⟨q, e, p, s, mi, v, nx, h1, h2, h3, h4⟩ := hwj
        have := phase_closed K hWc hWz hGz hi hj hgj hlz (hzs j hj) h1 (by omega)
        obtain ⟨r, hr⟩ := this
        exact ⟨r, e, p, s, mi, v, nx, hr.symm, h2, h3, h4⟩
      have hdx := hdone x hWx hGx hxs hlx rfl
      have hdy := hdone y hWy hGy hys hly hpy
      have hm : ∀ z : XCfg σ α V T C ι, (∀ j ∈ K.ids, z.H j <:+ c.H j) →
          (∀ j ∈ K.ids, ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i)) →
          ∀ k ∈ K.ids, ∀ n', WrAt K S0 m0 k (z.H k) a n' → n' ≤ n := by
        intro z hzs hb k hk n' hw
        exact hmaxP n' ⟨hb k hk n' hw, k, hk, wrAt_mono K hw (hzs k hk)⟩
      obtain ⟨⟨mjx, hrjx⟩, _⟩ := hWx j hj
      obtain ⟨⟨mjy, hrjy⟩, _⟩ := hWy j hj
      rw [mem_of_max K hxm hj hdx (hm x hxs hbx) hrjx, mem_of_max K hym hj hdy (hm y hys hby) hrjy]
      -- `j`'s views agree at `a`: the longer history has no extra write to `a`
      rcases Nat.le_total (x.H j).length (y.H j).length with hl | hl
      · exact view_same K hWc hGx hi hj hgj hlx (hxs j hj)
          (List.suffix_of_suffix_length_le (hxs j hj) (hys j hj) hl) (hys j hj)
          (hby j hj) hrjx hrjy
      · have hpy' : ph (y.H i) = ph (x.H i) := hpy
        exact (view_same K hWc hGy hi hj hgj hly (hys j hj)
          (List.suffix_of_suffix_length_le (hys j hj) (hxs j hj) hl) (hxs j hj)
          (fun n hw => hpy' ▸ hbx j hj n hw) hrjy hrjx).symm
    · -- nobody has written `a`: both hold the start value
      have hnone : ∀ z : XCfg σ α V T C ι, (∀ j ∈ K.ids, z.H j <:+ c.H j) →
          (∀ j ∈ K.ids, ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i)) →
          ∀ j ∈ K.ids, ∀ n, ¬ WrAt K S0 m0 j (z.H j) a n := by
        intro z hzs hb j hj n hw
        exact hex ⟨n, hb j hj n hw, j, hj, wrAt_mono K hw (hzs j hj)⟩
      rw [hxm.1 a (hnone x hxs hbx), hym.1 a (hnone y hys hby)]

/-- Along the reference execution: the memory invariant holds, and every recorded read
returned the value that any configuration following the reference holds when the reader is at
the same position. -/
theorem readsP {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S) (hrf : PhaseRaceFree K S0 m0 c.H) {z : XCfg σ α V T C ι}
    (hz : XStar K (XCfg.start S0 m0) z) :
    (∀ i ∈ K.ids, z.H i <:+ c.H i) → MemInvP K S0 m0 z ∧
      ∀ i ∈ K.ids, ∀ q v p, z.H i = q ++ .rd v :: p → ∀ y, Follows K S0 m0 c y → y.H i = p →
        ∃ a k, K.step (y.S i) = .rd a k ∧ y.m a = v := by
  induction hz with
  | refl =>
    intro _
    refine ⟨memInvP_start K, fun i _ q v p h => ?_⟩
    simp [XCfg.start] at h
  | @tail y z hy hs ih =>
    intro hsuf
    obtain ⟨hmem, hrd⟩ := ih (fun i hi => (xstep_suffix K hs i).trans (hsuf i hi))
    obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hy
    refine ⟨memInvP_step K hrf hWy hGy hs hsuf hmem, ?_⟩
    have hfy : Follows K S0 m0 c y :=
      ⟨hy, fun i hi => (xstep_suffix K hs i).trans (hsuf i hi), hmem⟩
    cases hs with
    | @rd S m H i a k hi hst =>
      intro j hj q v p h y' hy' hp
      by_cases hji : j = i
      · subst hji
        simp only [upd_same] at h
        rcases cons_eq_append_cons h with ⟨_, he, hp'⟩ | ⟨q', _, h'⟩
        · cases he; subst hp'
          obtain ⟨⟨mi, hrep⟩, _⟩ := hWy j hj
          obtain ⟨⟨mi', hrep'⟩, _⟩ := (xstar_inv K S0 m0 hy'.1).1 j hj
          rw [hp] at hrep'
          have hS : y'.S j = S j := by
            rw [hrep] at hrep'; exact (Prod.mk.inj (Option.some.inj hrep')).1.symm
          exact ⟨a, k, hS ▸ hst, (value_at_read K hc hcs hrf hfy hy' hj hp.symm hst).symm⟩
        · exact hrd j hj q' v p h' y' hy' hp
      · simp only [upd, hji, ite_false] at h
        exact hrd j hj q v p h y' hy' hp
    | @wr S m H i a v' n hi hst =>
      intro j hj q v p h y' hy' hp
      by_cases hji : j = i
      · subst hji
        simp only [upd_same] at h
        rcases cons_eq_append_cons h with ⟨_, he, _⟩ | ⟨q', _, h'⟩
        · cases he
        · exact hrd j hj q' v p h' y' hy' hp
      · simp only [upd, hji, ite_false] at h
        exact hrd j hj q v p h y' hy' hp
    | @coll S m H g t hex hall =>
      intro j hj q v p h y' hy' hp
      cases hpj : part K S g j with
      | none =>
        simp only [fireH_of_none K hpj] at h
        exact hrd j hj q v p h y' hy' hp
      | some cj =>
        simp only [fireH_of_some K hpj] at h
        rcases cons_eq_append_cons h with ⟨_, he, _⟩ | ⟨q', _, h'⟩
        · cases he
        · exact hrd j hj q' v p h' y' hy' hp

/-- **Tracking.** Every execution from the start follows the reference. -/
theorem trackP {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S) (hrf : PhaseRaceFree K S0 m0 c.H) {y : XCfg σ α V T C ι}
    (hy : XStar K (XCfg.start S0 m0) y) :
    (∀ i ∈ K.ids, y.H i <:+ c.H i) ∧ MemInvP K S0 m0 y := by
  obtain ⟨hWc, hGc⟩ := xstar_inv K S0 m0 hc
  have hrd := (readsP K hc hcs hrf hc (fun i _ => List.suffix_refl _)).2
  induction hy with
  | refl => exact ⟨fun i _ => by simp [XCfg.start], memInvP_start K⟩
  | @tail y z hy hs ih =>
    obtain ⟨hsuf, hmem⟩ := ih
    obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hy
    have hfy : Follows K S0 m0 c y := ⟨hy, hsuf, hmem⟩
    have hsuf' : ∀ i ∈ K.ids, z.H i <:+ c.H i := by
      cases hs with
      | @rd S m H i a k hi hst =>
        obtain ⟨⟨mi, hrep⟩, _⟩ := hWy i hi
        obtain ⟨q, e, y', hce, hr⟩ := next_ev K hWc hcs hi (hsuf i hi) hrep (by simp [hst])
        obtain ⟨v, rfl, _⟩ := rstep_rd K hst hr
        obtain ⟨a', k', hst', hv⟩ := hrd i hi q v (H i) hce _ hfy rfl
        rw [hst] at hst'; cases hst'
        intro j hj
        by_cases hji : j = i
        · subst hji
          have hv' : m a = v := hv
          simp only [upd_same, hv']; exact ⟨q, hce.symm⟩
        · simp only [upd, hji, ite_false]; exact hsuf j hj
      | @wr S m H i a v n hi hst =>
        obtain ⟨⟨mi, hrep⟩, _⟩ := hWy i hi
        obtain ⟨q, e, y', hce, hr⟩ := next_ev K hWc hcs hi (hsuf i hi) hrep (by simp [hst])
        obtain ⟨rfl, _⟩ := rstep_wr K hst hr
        intro j hj
        by_cases hji : j = i
        · subst hji; simp only [upd_same]; exact ⟨q, hce.symm⟩
        · simp only [upd, hji, ite_false]; exact hsuf j hj
      | @coll S m H g t hex hall =>
        have hnext := coll_next K hWc hGc hcs hWy hGy hsuf hex hall
        intro j hj
        cases hp : part K S g j with
        | none => simp only [fireH_of_none K hp]; exact hsuf j hj
        | some cj =>
          simp only [fireH_of_some K hp]
          obtain ⟨q, hq⟩ := hnext j hj cj hp
          exact ⟨q, hq.symm⟩
    exact ⟨hsuf', memInvP_step K hrf hWy hGy hs hsuf' hmem⟩

/-- Two configurations following the reference with the same histories hold the same memory. -/
theorem final_eq {c x y : XCfg σ α V T C ι} (hx : Follows K S0 m0 c x)
    (hy : Follows K S0 m0 c y) (hH : ∀ j ∈ K.ids, x.H j = y.H j) : x.m = y.m := by
  obtain ⟨hxr, hxs, hxm⟩ := hx
  obtain ⟨hyr, _, hym⟩ := hy
  obtain ⟨hWx, _⟩ := xstar_inv K S0 m0 hxr
  obtain ⟨hWy, _⟩ := xstar_inv K S0 m0 hyr
  funext a
  by_cases hex : ∃ n, ∃ j ∈ K.ids, WrAt K S0 m0 j (x.H j) a n
  · obtain ⟨n, ⟨j, hj, hw⟩, hmax⟩ := exists_max (fun n => ∃ j ∈ K.ids, WrAt K S0 m0 j (x.H j) a n)
      ((K.ids.map (fun k => ph (x.H k))).sum) hex
      (fun n ⟨k, hk, hw⟩ => Nat.le_trans (wrAt_le K hw) (le_sum (f := fun k => ph (x.H k)) hk))
    have hmx : ∀ k ∈ K.ids, ∀ n', WrAt K S0 m0 k (x.H k) a n' → n' ≤ n :=
      fun k hk n' hw => hmax n' ⟨k, hk, hw⟩
    obtain ⟨⟨mx, hrx⟩, _⟩ := hWx j hj
    obtain ⟨⟨my, hry⟩, _⟩ := hWy j hj
    rw [mem_of_max K hxm hj hw hmx hrx, mem_of_max K hym hj (hH j hj ▸ hw)
      (fun k hk n' h => hmx k hk n' (hH k hk ▸ h)) hry]
    rw [← hH j hj, hrx] at hry
    exact congrFun (Prod.mk.inj (Option.some.inj hry)).2 a
  · have hn : ∀ j ∈ K.ids, ∀ n, ¬ WrAt K S0 m0 j (x.H j) a n := fun j hj n h => hex ⟨n, j, hj, h⟩
    rw [hxm.1 a hn, hym.1 a (fun j hj n h => hn j hj n (hH j hj ▸ h))]

/-- **One barrier interval, lanes of a SIMD group communicating across collectives.** As
`Phases.epoch_det`, with the interpreter's check `PhaseRaceFree` in place of `RaceFree`. -/
theorem epoch_det_sg {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S) (hrf : PhaseRaceFree K S0 m0 c.H)
    {d : Config σ α V ι} (hd : Star (WStep K) (S0, m0) d) (hds : Stopped K d.1) :
    d = (c.S, c.m) := by
  obtain ⟨y, hy, rfl⟩ := lift K (XCfg.start S0 m0) hd
  obtain ⟨hsuf, hmem⟩ := trackP K hc hcs hrf hy
  obtain ⟨hsufc, hmemc⟩ := trackP K hc hcs hrf hc
  obtain ⟨hWc, _⟩ := xstar_inv K S0 m0 hc
  obtain ⟨hWy, _⟩ := xstar_inv K S0 m0 hy
  have hH : ∀ i ∈ K.ids, y.H i = c.H i := fun i hi => by
    obtain ⟨⟨mi, hrep⟩, _⟩ := hWy i hi
    exact (stopped_eq K hWc hi (hsuf i hi) hrep (hds i hi)).symm
  have hS : y.S = c.S := funext fun i => by
    by_cases hi : i ∈ K.ids
    · obtain ⟨⟨mi, hrep⟩, _⟩ := hWy i hi
      obtain ⟨⟨mc, hrc⟩, _⟩ := hWc i hi
      rw [← hH i hi, hrep] at hrc
      exact (Prod.mk.inj (Option.some.inj hrc)).1
    · rw [(xstar_frame K hy i hi).1, (xstar_frame K hc i hi).1]
  have hm : y.m = c.m := final_eq K ⟨hy, hsuf, hmem⟩ ⟨hc, hsufc, hmemc⟩ hH
  show (y.S, y.m) = (c.S, c.m)
  rw [hS, hm]

end Track

/-! ## The whole kernel -/

section Main
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

/-- `Phases.Run` with the interpreter's check `PhaseRaceFree` in each barrier interval. -/
inductive RunP : (ι → σ) → (α → V) → Config σ α V ι → Prop
  | last {S0 : ι → σ} {m0 : α → V} (c : XCfg σ α V T C ι) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, K.step (c.S i) = .halt) →
      PhaseRaceFree K S0 m0 c.H → RunP S0 m0 (c.S, c.m)
  | next {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (c : XCfg σ α V T C ι) (t : T) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, ∃ n, K.step (c.S i) = .bar t n) →
      PhaseRaceFree K S0 m0 c.H → RunP (barFire K c.S) c.m fin → RunP S0 m0 fin

/-- **Schedule independence with intra-SIMD-group communication across collectives.**
`Phases.phased_det` with `PhaseRaceFree`: if the interpreter's run passes the check in every
barrier interval, every complete execution of the kernel ends in exactly `fin`. -/
theorem phased_det_sg (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : RunP K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → (∀ i ∈ K.ids, K.step (d.1 i) = .halt) → d = fin := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  induction hr with
  | @last S0 m0 c hc hch hrf =>
    intro d hd hdh
    have hcs : Stopped K c.S := fun i hi => Or.inl (hch i hi)
    rcases star_split K hd with h1 | ⟨y, t, hy, hbar, _⟩
    · exact epoch_det_sg K hc hcs hrf h1 (fun i hi => Or.inl (hdh i hi))
    · have := epoch_det_sg K hc hcs hrf hy (fun i hi => Or.inr ⟨t, hbar i hi⟩)
      obtain ⟨n, hn⟩ := hbar i0 hi0
      rw [this] at hn; rw [hch i0 hi0] at hn; cases hn
  | @next S0 m0 fin c t hc hcb hrf _ ih =>
    intro d hd hdh
    have hcs : Stopped K c.S := fun i hi => Or.inr ⟨t, hcb i hi⟩
    rcases star_split K hd with h1 | ⟨y, t', hy, hbar, hrest⟩
    · have := epoch_det_sg K hc hcs hrf h1 (fun i hi => Or.inl (hdh i hi))
      obtain ⟨n, hn⟩ := hcb i0 hi0
      subst this
      have h0 := hdh i0 hi0
      simp only at h0
      rw [h0] at hn; cases hn
    · have := epoch_det_sg K hc hcs hrf hy (fun i hi => Or.inr ⟨t', hbar i hi⟩)
      rw [this] at hrest
      exact ih d hrest hdh

end Main

end AIRLean.SimdPhases
