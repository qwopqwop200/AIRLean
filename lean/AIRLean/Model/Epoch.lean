/-! # Schedule independence of race-free barrier epochs (`final_unique`, `final_mem_eq_solo`) -/

namespace AIRLean.Epoch

universe u v
variable {σ α V ι : Type u} [DecidableEq α] [DecidableEq ι]

/-- One step of a thread: read an address, write a value, or halt. -/
inductive Act (σ α V : Type u) where
  | rd (a : α) (k : V → σ) | wr (a : α) (v : V) (next : σ) | halt

/-- Point update of a function. -/
def upd {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) (b : β) (c : γ) : β → γ :=
  fun x => if x = b then c else f x

@[simp] theorem upd_same {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) (b : β) (c : γ) :
    upd f b c b = c := by simp [upd]

@[simp] theorem upd_other {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) {b x : β} (c : γ)
    (h : x ≠ b) : upd f b c x = f x := by simp [upd, h]

section Solo
variable (step : σ → Act σ α V)

def soloStep : σ × (α → V) → Option (σ × (α → V))
  | (s, m) => match step s with | .rd a k => some (k (m a), m) | .wr a v n => some (n, upd m a v) | .halt => none

def soloN : Nat → σ × (α → V) → Option (σ × (α → V))
  | 0, c => some c | k + 1, c => (soloN k c).bind (soloStep step)

def Reads (c : σ × (α → V)) (a : α) : Prop :=
  ∃ j s m k, soloN step j c = some (s, m) ∧ step s = .rd a k

def Writes (c : σ × (α → V)) (a : α) : Prop :=
  ∃ j s m v n, soloN step j c = some (s, m) ∧ step s = .wr a v n

theorem soloN_none_succ {k : Nat} {c : σ × (α → V)} (h : soloN step k c = none) :
    soloN step (k + 1) c = none := by simp [soloN, h]

theorem soloN_none_le {k k' : Nat} {c : σ × (α → V)} (h : soloN step k c = none) (hk : k ≤ k') :
    soloN step k' c = none := by
  induction hk with | refl => exact h | step _ ih => exact soloN_none_succ step ih

theorem soloN_after_halt {k : Nat} {c : σ × (α → V)} {s : σ} {m : α → V}
    (h : soloN step k c = some (s, m)) (hh : step s = .halt) : soloN step (k + 1) c = none := by
  simp [soloN, h, soloStep, hh]

theorem halt_unique {c : σ × (α → V)} {k k' : Nat} {s s' : σ} {m m' : α → V}
    (h : soloN step k c = some (s, m)) (hh : step s = .halt)
    (h' : soloN step k' c = some (s', m')) (hh' : step s' = .halt) : s = s' ∧ m = m' := by
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hgt
  · exact absurd h' (by rw [soloN_none_le step (soloN_after_halt step h hh) hlt]; simp)
  · rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  · exact absurd h (by rw [soloN_none_le step (soloN_after_halt step h' hh') hgt]; simp)

end Solo

section Interleaving
variable (step : σ → Act σ α V) (ids : List ι)

abbrev Config (σ α V ι : Type u) := (ι → σ) × (α → V)

inductive IStep : Config σ α V ι → Config σ α V ι → Prop
  | rd {S : ι → σ} {m : α → V} {i : ι} {a : α} {k : V → σ} :
      i ∈ ids → step (S i) = .rd a k → IStep (S, m) (upd S i (k (m a)), m)
  | wr {S : ι → σ} {m : α → V} {i : ι} {a : α} {v : V} {n : σ} :
      i ∈ ids → step (S i) = .wr a v n → IStep (S, m) (upd S i n, upd m a v)

inductive Reach : Config σ α V ι → Config σ α V ι → Prop
  | refl (c) : Reach c c
  | tail {c d e} : Reach c d → IStep step ids d e → Reach c e

def Done (c : Config σ α V ι) : Prop := ∀ i ∈ ids, step (c.1 i) = .halt

variable (init : ι → σ) (m0 : α → V)

def DRF : Prop :=
  ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ a,
    Writes step (init i, m0) a → ¬ Reads step (init j, m0) a ∧ ¬ Writes step (init j, m0) a

def Inv (c : Config σ α V ι) : Prop :=
  (∀ i ∈ ids, ∃ k mi, soloN step k (init i, m0) = some (c.1 i, mi) ∧
      ∀ a, (Reads step (init i, m0) a ∨ Writes step (init i, m0) a) → c.2 a = mi a) ∧
  (∀ a, (∀ i ∈ ids, ¬ Writes step (init i, m0) a) → c.2 a = m0 a)

omit [DecidableEq ι] in
theorem inv_init : Inv step ids init m0 (init, m0) :=
  ⟨fun _ _ => ⟨0, m0, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem inv_step (hdrf : DRF step ids init m0) {c d : Config σ α V ι}
    (hc : Inv step ids init m0 c) (hs : IStep step ids c d) : Inv step ids init m0 d := by
  obtain ⟨hloc, hfree⟩ := hc
  cases hs with
  | @rd S m i a k hi hst =>
    obtain ⟨ki, mi, hki, hag⟩ := hloc i hi
    have hval : m a = mi a := hag a (.inl ⟨ki, S i, mi, k, hki, hst⟩)
    refine ⟨fun j hj => ?_, hfree⟩
    by_cases hji : j = i
    · subst hji; exact ⟨ki + 1, mi, by simp [soloN, hki, soloStep, hst, hval], hag⟩
    · obtain ⟨kj, mj, hkj, hagj⟩ := hloc j hj; exact ⟨kj, mj, by simpa [upd, hji] using hkj, hagj⟩
  | @wr S m i a v n hi hst =>
    obtain ⟨ki, mi, hki, hag⟩ := hloc i hi
    have hwa : Writes step (init i, m0) a := ⟨ki, S i, mi, v, n, hki, hst⟩
    refine ⟨fun j hj => ?_, fun b hb => by
      by_cases hba : b = a
      · exact absurd (hba ▸ hwa) (hb i hi)
      · simpa [upd_other _ _ hba] using hfree b hb⟩
    by_cases hji : j = i
    · subst hji; refine ⟨ki + 1, upd mi a v, by simp [soloN, hki, soloStep, hst], fun b hb => ?_⟩
      by_cases hba : b = a <;> simp [upd, hba]; exact hag b hb
    · obtain ⟨kj, mj, hkj, hagj⟩ := hloc j hj
      refine ⟨kj, mj, by simpa [upd, hji] using hkj, fun b hb => ?_⟩
      by_cases hba : b = a
      · subst hba; exact (hb.elim (hdrf i hi j hj (Ne.symm hji) b hwa).1 (hdrf i hi j hj (Ne.symm hji) b hwa).2).elim
      · simpa [upd_other _ _ hba] using hagj b hb

theorem inv_reach (hdrf : DRF step ids init m0) {c : Config σ α V ι}
    (h : Reach step ids (init, m0) c) : Inv step ids init m0 c := by
  induction h with | refl => exact inv_init step ids init m0 | tail _ hs ih => exact inv_step step ids init m0 hdrf ih hs

theorem final_mem_eq_solo (hdrf : DRF step ids init m0) {c : Config σ α V ι}
    (h : Reach step ids (init, m0) c) (hd : Done step ids c) :
    (∀ i ∈ ids, ∃ k mi, soloN step k (init i, m0) = some (c.1 i, mi) ∧
        step (c.1 i) = .halt ∧ ∀ a, Writes step (init i, m0) a → c.2 a = mi a) ∧
    (∀ a, (∀ i ∈ ids, ¬ Writes step (init i, m0) a) → c.2 a = m0 a) :=
  let ⟨hloc, hfree⟩ := inv_reach step ids init m0 hdrf h
  ⟨fun i hi => let ⟨k, mi, hk, hag⟩ := hloc i hi; ⟨k, mi, hk, hd i hi, fun a ha => hag a (.inr ha)⟩, hfree⟩

/-- **Schedule independence.** Under `DRF`, any two complete interleavings end in the same memory and states. -/
theorem final_unique (hdrf : DRF step ids init m0) {c d : Config σ α V ι}
    (hc : Reach step ids (init, m0) c) (hcd : Done step ids c)
    (hd : Reach step ids (init, m0) d) (hdd : Done step ids d) :
    (∀ i ∈ ids, c.1 i = d.1 i) ∧ c.2 = d.2 := by
  obtain ⟨hc1, hc2⟩ := final_mem_eq_solo step ids init m0 hdrf hc hcd
  obtain ⟨hd1, hd2⟩ := final_mem_eq_solo step ids init m0 hdrf hd hdd
  refine ⟨fun i hi => let ⟨_, _, hk, hh, _⟩ := hc1 i hi; let ⟨_, _, hk', hh', _⟩ := hd1 i hi; (halt_unique step hk hh hk' hh').1, funext fun a => ?_⟩
  by_cases hw : ∃ i ∈ ids, Writes step (init i, m0) a
  · obtain ⟨i, hi, hwa⟩ := hw; obtain ⟨_, _, hk, hh, hcw⟩ := hc1 i hi; obtain ⟨_, _, hk', hh', hdw⟩ := hd1 i hi
    rw [hcw a hwa, hdw a hwa, (halt_unique step hk hh hk' hh').2]
  · exact (hc2 a fun i hi h => hw ⟨i, hi, h⟩).trans (hd2 a fun i hi h => hw ⟨i, hi, h⟩).symm

end Interleaving

end AIRLean.Epoch
