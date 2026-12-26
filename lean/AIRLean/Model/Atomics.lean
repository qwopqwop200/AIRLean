import AIRLean.Model.Epoch

/-! # Atomic RMWs and benign write/write overlaps (`atomic_final_unique`, `AOp.comm`, `rmw_old_values_differ`) -/

namespace AIRLean.Atomics
open AIRLean.Epoch (upd upd_same upd_other)

def dedup {β : Type _} [DecidableEq β] : List β → List β
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

theorem mem_dedup {β : Type _} [DecidableEq β] {a : β} : ∀ {l : List β}, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | b :: l => by
    by_cases h : b ∈ l
    · simp only [dedup, h, ite_true, mem_dedup, List.mem_cons]; exact ⟨Or.inr, fun h' => h'.elim (· ▸ h) id⟩
    · simp [dedup, h, mem_dedup]

theorem nodup_dedup {β : Type _} [DecidableEq β] : ∀ (l : List β), (dedup l).Nodup
  | [] => List.nodup_nil
  | b :: l => by
    by_cases h : b ∈ l
    · simp only [dedup, h, ite_true]; exact nodup_dedup l
    · simp only [dedup, h, ite_false]; exact List.nodup_cons.mpr ⟨fun h' => h (mem_dedup.mp h'), nodup_dedup l⟩

set_option linter.unusedSectionVars false

universe u
variable {σ α V ι : Type u} [DecidableEq α] [DecidableEq ι]

inductive AAct (σ α V : Type u) where
  | rd (a : α) (k : V → σ) | wr (a : α) (v : V) (next : σ)
  | rmw (a : α) (f : V → V) (k : V → σ) | halt

section Solo
variable (step : σ → AAct σ α V) (m0 : α → V)

def soloStep : σ × (α → V → V) → Option (σ × (α → V → V))
  | (s, g) => match step s with
    | .rd a k => some (k (g a (m0 a)), g)
    | .wr a v n => some (n, upd g a (fun _ => v))
    | .rmw a f k => some (k (g a (m0 a)), upd g a (f ∘ g a))
    | .halt => none

def run (s0 : σ) : Nat → Option (σ × (α → V → V))
  | 0 => some (s0, fun _ => id)
  | j + 1 => (run s0 j).bind (soloStep step m0)

def Reads (s0 : σ) (a : α) : Prop := ∃ j s g k, run step m0 s0 j = some (s, g) ∧ step s = .rd a k
def Writes (s0 : σ) (a : α) : Prop := ∃ j s g v n, run step m0 s0 j = some (s, g) ∧ step s = .wr a v n
def Rmws (s0 : σ) (a : α) : Prop := ∃ j s g f k, run step m0 s0 j = some (s, g) ∧ step s = .rmw a f k
def Mods (s0 : σ) (a : α) : Prop := Writes step m0 s0 a ∨ Rmws step m0 s0 a
def Touch (s0 : σ) (a : α) : Prop := Reads step m0 s0 a ∨ Mods step m0 s0 a
def WroteBy (s0 : σ) (K : Nat) (a : α) : Prop :=
  ∃ j < K, ∃ s g v n, run step m0 s0 j = some (s, g) ∧ step s = .wr a v n

variable {step m0}

theorem run_succ_some {s0 : σ} {j : Nat} {s s' : σ} {g g' : α → V → V}
    (h : run step m0 s0 j = some (s, g)) (h' : soloStep step m0 (s, g) = some (s', g')) :
    run step m0 s0 (j + 1) = some (s', g') := by simp [run, h, h']

theorem run_succ_inv {s0 : σ} {j : Nat} {s : σ} {g : α → V → V}
    (h : run step m0 s0 (j + 1) = some (s, g)) :
    ∃ s' g', run step m0 s0 j = some (s', g') ∧ soloStep step m0 (s', g') = some (s, g) := by
  simp only [run, Option.bind_eq_some_iff] at h; obtain ⟨⟨s', g'⟩, h1, h2⟩ := h; exact ⟨s', g', h1, h2⟩

theorem run_none_le {s0 : σ} {k k' : Nat} (h : run step m0 s0 k = none) (hk : k ≤ k') :
    run step m0 s0 k' = none := by
  induction hk with | refl => exact h | step _ ih => simp [run, ih]

theorem run_halt {s0 : σ} {k : Nat} {s : σ} {g : α → V → V}
    (h : run step m0 s0 k = some (s, g)) (hh : step s = .halt) :
    run step m0 s0 (k + 1) = none := by simp [run, h, soloStep, hh]

theorem halt_unique {s0 : σ} {k k' : Nat} {s s' : σ} {g g' : α → V → V}
    (h : run step m0 s0 k = some (s, g)) (hh : step s = .halt)
    (h' : run step m0 s0 k' = some (s', g')) (hh' : step s' = .halt) :
    k = k' ∧ s = s' ∧ g = g' := by
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hgt
  · exact absurd h' (by rw [run_none_le (run_halt h hh) hlt]; simp)
  · rw [h] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩
  · exact absurd h (by rw [run_none_le (run_halt h' hh') hgt]; simp)

theorem eff_id {s0 : σ} {a : α} (hw : ¬ Writes step m0 s0 a) (hr : ¬ Rmws step m0 s0 a) :
    ∀ {j : Nat} {s : σ} {g : α → V → V}, run step m0 s0 j = some (s, g) → g a = id
  | 0, _, _, h => by simp [run] at h; rw [← h.2]
  | j + 1, _, _, h => by
    obtain ⟨s', g', hj, hst⟩ := run_succ_inv h; simp only [soloStep] at hst
    cases hs : step s' with
    | rd _ _ => rw [hs] at hst; cases hst; exact eff_id hw hr hj
    | wr b v _ => rw [hs] at hst; cases hst; rw [upd_other _ _ (show a ≠ b from fun he => hw ⟨j, s', g', v, _, hj, he ▸ hs⟩)]; exact eff_id hw hr hj
    | rmw b f k => rw [hs] at hst; cases hst; rw [upd_other _ _ (show a ≠ b from fun he => hr ⟨j, s', g', f, k, hj, he ▸ hs⟩)]; exact eff_id hw hr hj
    | halt => rw [hs] at hst; cases hst

theorem wroteBy_succ {s0 : σ} {j : Nat} {s : σ} {g : α → V → V} {a : α}
    (hj : run step m0 s0 j = some (s, g)) :
    WroteBy step m0 s0 (j + 1) a ↔ WroteBy step m0 s0 j a ∨ ∃ v n, step s = .wr a v n := by
  refine ⟨?_, fun h => h.elim (fun ⟨j', hj', r⟩ => ⟨j', Nat.lt_succ_of_lt hj', r⟩) (fun ⟨v, n, hs⟩ => ⟨j, Nat.lt_succ_self j, s, g, v, n, hj, hs⟩)⟩
  rintro ⟨j', hj', s', g', v, n, hr, hs⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
  · exact .inl ⟨j', hlt, s', g', v, n, hr, hs⟩
  · rw [hj] at hr; cases hr; exact .inr ⟨v, n, hs⟩

theorem wroteBy_writes {s0 : σ} {K : Nat} {a : α} (h : WroteBy step m0 s0 K a) :
    Writes step m0 s0 a := let ⟨j, _, r⟩ := h; ⟨j, r⟩

theorem wroteBy_of_halt {s0 : σ} {K : Nat} {s : σ} {g : α → V → V} {a : α}
    (h : run step m0 s0 K = some (s, g)) (hh : step s = .halt) (hw : Writes step m0 s0 a) :
    WroteBy step m0 s0 K a := by
  obtain ⟨j, s', g', v, n, hr, hs⟩ := hw
  rcases Nat.lt_trichotomy j K with hlt | rfl | hgt
  · exact ⟨j, hlt, s', g', v, n, hr, hs⟩
  · rw [h] at hr; cases hr; rw [hh] at hs; cases hs
  · exact absurd hr (by rw [run_none_le (run_halt h hh) hgt]; simp)

end Solo

def compAll (F : ι → V → V) : List ι → V → V
  | [] => id
  | j :: l => F j ∘ compAll F l

theorem compAll_congr {F F' : ι → V → V} :
    ∀ {l : List ι}, (∀ j ∈ l, F j = F' j) → compAll F l = compAll F' l
  | [], _ => rfl
  | j :: _, h => by simp only [compAll]; rw [h j (by simp), compAll_congr fun x hx => h x (by simp [hx])]

theorem compAll_upd {F : ι → V → V} {i : ι} {f : V → V} :
    ∀ {l : List ι}, l.Nodup → i ∈ l → (∀ j ∈ l, ∀ x, f (F j x) = F j (f x)) →
      compAll (upd F i (f ∘ F i)) l = f ∘ compAll F l
  | [], _, hi, _ => by simp at hi
  | j :: l, hnd, hi, hc => by
    rw [List.nodup_cons] at hnd; simp only [compAll]
    by_cases hji : j = i
    · subst hji
      rw [compAll_congr (F' := F) (fun x hx => upd_other _ _ (show x ≠ j from fun he => hnd.1 (he ▸ hx))), upd_same]; rfl
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      rw [compAll_upd hnd.2 hil (fun x hx => hc x (by simp [hx])), upd_other _ _ hji]
      exact funext fun x => (hc j (by simp) _).symm

section Interleaving
variable (step : σ → AAct σ α V) (ids : List ι) (init : ι → σ) (m0 : α → V)

abbrev Config (σ α V ι : Type u) := (ι → σ) × (α → V)

inductive IStep : Config σ α V ι → Config σ α V ι → Prop
  | rd {S : ι → σ} {m : α → V} {i : ι} {a : α} {k : V → σ} :
      i ∈ ids → step (S i) = .rd a k → IStep (S, m) (upd S i (k (m a)), m)
  | wr {S : ι → σ} {m : α → V} {i : ι} {a : α} {v : V} {n : σ} :
      i ∈ ids → step (S i) = .wr a v n → IStep (S, m) (upd S i n, upd m a v)
  | rmw {S : ι → σ} {m : α → V} {i : ι} {a : α} {f : V → V} {k : V → σ} :
      i ∈ ids → step (S i) = .rmw a f k → IStep (S, m) (upd S i (k (m a)), upd m a (f (m a)))

inductive Reach : Config σ α V ι → Config σ α V ι → Prop
  | refl (c) : Reach c c
  | tail {c d e} : Reach c d → IStep step ids d e → Reach c e

def Done (c : Config σ α V ι) : Prop := ∀ i ∈ ids, step (c.1 i) = .halt

def Upd (a : α) (f : V → V) : Prop :=
  ∃ i ∈ ids, ∃ j s g k, run step m0 (init i) j = some (s, g) ∧ step s = .rmw a f k

def Excl (a : α) : Prop :=
  ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → Mods step m0 (init i) a → ¬ Touch step m0 (init j) a

def AtomicOK (a : α) : Prop :=
  (∀ i ∈ ids, ¬ Reads step m0 (init i) a ∧ ¬ Writes step m0 (init i) a) ∧
  (∀ i ∈ ids, ∀ j s g f k, run step m0 (init i) j = some (s, g) → step s = .rmw a f k → ∀ x y, k x = k y) ∧
  (∀ f f', Upd step ids init m0 a f → Upd step ids init m0 a f' → ∀ x, f (f' x) = f' (f x))

def LastSame (a : α) : Prop :=
  (∀ i ∈ ids, ¬ Reads step m0 (init i) a ∧ ¬ Rmws step m0 (init i) a) ∧
  ∃ v, ∀ i ∈ ids, Writes step m0 (init i) a →
    ∀ j s g, run step m0 (init i) j = some (s, g) → step s = .halt → g a (m0 a) = v

def Safe : Prop :=
  ∀ a, Excl step ids init m0 a ∨ AtomicOK step ids init m0 a ∨ LastSame step ids init m0 a

structure InvKG (K : ι → Nat) (G : ι → α → V → V) (c : Config σ α V ι) : Prop where
  run : ∀ i ∈ ids, run step m0 (init i) (K i) = some (c.1 i, G i)
  free : ∀ a, (∀ i ∈ ids, ¬ Mods step m0 (init i) a) → c.2 a = m0 a
  excl : ∀ a, Excl step ids init m0 a → ∀ i ∈ ids, Mods step m0 (init i) a → c.2 a = G i a (m0 a)
  atom : ∀ a, AtomicOK step ids init m0 a →
    c.2 a = compAll (fun j => G j a) (dedup ids) (m0 a) ∧
    ∀ j ∈ ids, ∀ f, Upd step ids init m0 a f → ∀ x, f (G j a x) = G j a (f x)
  last : ∀ a, LastSame step ids init m0 a →
    ((∀ j ∈ ids, ¬ WroteBy step m0 (init j) (K j) a) → c.2 a = m0 a) ∧
    ((∃ j ∈ ids, WroteBy step m0 (init j) (K j) a) →
      ∃ j ∈ ids, WroteBy step m0 (init j) (K j) a ∧ c.2 a = G j a (m0 a))

def Inv (c : Config σ α V ι) : Prop := ∃ K G, InvKG step ids init m0 K G c

variable {step ids init m0}

theorem inv_init : Inv step ids init m0 (init, m0) := by
  have hid : ∀ l : List ι, compAll (fun (_ : ι) => (id : V → V)) l = id := fun l => by
    induction l with | nil => rfl | cons _ _ ih => simp [compAll, ih]
  exact ⟨fun _ => 0, fun _ _ => id, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ => ⟨by simp [hid], fun _ _ _ _ _ => rfl⟩,
    fun _ _ => ⟨fun _ => rfl, fun ⟨_, _, _, hj', _⟩ => absurd hj' (Nat.not_lt_zero _)⟩⟩⟩

theorem upd_eff_other {G : ι → α → V → V} {i j : ι} {a b : α} {e : V → V} (h : b ≠ a) :
    upd G i (upd (G i) a e) j b = G j b := by by_cases hji : j = i <;> simp [upd, hji, h]

theorem upd_K_wrote {K : ι → Nat} {i : ι} {s : σ} {g : α → V → V} {b : α}
    (hrun : run step m0 (init i) (K i) = some (s, g)) (hnw : ∀ v n, step s ≠ .wr b v n) (j : ι) :
    WroteBy step m0 (init j) (upd K i (K i + 1) j) b ↔ WroteBy step m0 (init j) (K j) b := by
  by_cases hji : j = i
  · subst hji; rw [upd_same, wroteBy_succ hrun]
    exact ⟨fun h => h.elim id fun ⟨v, n, h⟩ => absurd h (hnw v n), Or.inl⟩
  · rw [upd_other _ _ hji]

theorem last_frame {K : ι → Nat} {G G' : ι → α → V → V} {m m' : α → V} {i : ι} {s : σ}
    {g : α → V → V} {b : α} (hrun : run step m0 (init i) (K i) = some (s, g))
    (hnw : ∀ v n, step s ≠ .wr b v n) (hm : m' b = m b) (hG : ∀ j, G' j b = G j b)
    (h : ((∀ j ∈ ids, ¬ WroteBy step m0 (init j) (K j) b) → m b = m0 b) ∧
      ((∃ j ∈ ids, WroteBy step m0 (init j) (K j) b) →
        ∃ j ∈ ids, WroteBy step m0 (init j) (K j) b ∧ m b = G j b (m0 b))) :
    ((∀ j ∈ ids, ¬ WroteBy step m0 (init j) (upd K i (K i + 1) j) b) → m' b = m0 b) ∧
      ((∃ j ∈ ids, WroteBy step m0 (init j) (upd K i (K i + 1) j) b) →
        ∃ j ∈ ids, WroteBy step m0 (init j) (upd K i (K i + 1) j) b ∧ m' b = G' j b (m0 b)) := by
  simp only [upd_K_wrote hrun hnw]
  exact ⟨fun hn => hm ▸ h.1 hn, fun he => let ⟨j, hj, hw, hv⟩ := h.2 he; ⟨j, hj, hw, by rw [hm, hv, hG]⟩⟩

private theorem inv_run_upd {K : ι → Nat} {G G' : ι → α → V → V} {S : ι → σ} {i : ι} {s' : σ}
    (hrun : ∀ j ∈ ids, run step m0 (init j) (K j) = some (S j, G j))
    (hstep : soloStep step m0 (S i, G i) = some (s', G' i)) (hG : ∀ j, j ≠ i → G' j = G j)
    (hi : i ∈ ids) : ∀ j ∈ ids, run step m0 (init j) (upd K i (K i + 1) j) = some (upd S i s' j, G' j) :=
  fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa only [upd_same] using run_succ_some (hrun j hj) hstep
    · simp only [upd_other _ _ hji, hG j hji]; exact hrun j hj

private theorem inv_mod_free_excl {K : ι → Nat} {G : ι → α → V → V} {S : ι → σ} {m : α → V}
    (hI : InvKG step ids init m0 K G (S, m)) {i : ι} {a : α} {v' : V} {e : V → V}
    (hi : i ∈ ids) (hmod : Mods step m0 (init i) a) (hex : Excl step ids init m0 a → v' = e (m0 a)) :
    (∀ b, (∀ j ∈ ids, ¬ Mods step m0 (init j) b) → upd m a v' b = m0 b) ∧
    (∀ b, Excl step ids init m0 b → ∀ j ∈ ids, Mods step m0 (init j) b →
      upd m a v' b = upd G i (upd (G i) a e) j b (m0 b)) := by
  refine ⟨fun b hb => ?_, fun b hb j hj hmj => ?_⟩
  · by_cases hba : b = a
    · exact absurd (hba ▸ hmod) (hb i hi)
    · rw [upd_other _ _ hba]; exact hI.free b hb
  · by_cases hba : b = a
    · subst hba
      have hji : j = i := Classical.byContradiction fun hne => hb i hi j hj (Ne.symm hne) hmod (.inr hmj)
      subst hji; simp [hex hb]
    · rw [upd_other _ _ hba, upd_eff_other hba]; exact hI.excl b hb j hj hmj

theorem inv_step (hsafe : Safe step ids init m0) {c d : Config σ α V ι}
    (hc : Inv step ids init m0 c) (hs : IStep step ids c d) : Inv step ids init m0 d := by
  obtain ⟨K, G, hI⟩ := hc
  cases hs with
  | @rd S m i a k hi hst =>
    have hrun := hI.run i hi; have hra : Reads step m0 (init i) a := ⟨K i, S i, G i, k, hrun, hst⟩
    have hval : m a = G i a (m0 a) := by
      rcases hsafe a with hx | hx | hx
      · by_cases hm : ∃ j ∈ ids, Mods step m0 (init j) a
        · obtain ⟨j, hj, hmj⟩ := hm
          by_cases hji : j = i
          · subst hji; exact hI.excl a hx j hj hmj
          · exact absurd (.inl hra) (hx j hj i hi hji hmj)
        · have hn : ∀ j ∈ ids, ¬ Mods step m0 (init j) a := fun j hj h => hm ⟨j, hj, h⟩
          rw [show m a = m0 a from hI.free a hn, eff_id (fun h => hn i hi (.inl h)) (fun h => hn i hi (.inr h)) hrun]; rfl
      · exact absurd hra (hx.1 i hi).1
      · exact absurd hra (hx.1 i hi).1
    exact ⟨upd K i (K i + 1), G, ⟨inv_run_upd hI.run (by simp [soloStep, hst, hval]) (fun _ _ => rfl) hi,
      hI.free, hI.excl, hI.atom, fun b hb => last_frame hrun (by intro _ _ h; rw [hst] at h; cases h) rfl (fun _ => rfl) (hI.last b hb)⟩⟩
  | @wr S m i a v n hi hst =>
    have hrun := hI.run i hi; have hwa : Writes step m0 (init i) a := ⟨K i, S i, G i, v, n, hrun, hst⟩
    obtain ⟨hfree, hexcl⟩ := inv_mod_free_excl hI hi (.inl hwa) (v' := v) (e := fun _ => v) fun _ => rfl
    refine ⟨upd K i (K i + 1), upd G i (upd (G i) a (fun _ => v)),
      ⟨inv_run_upd hI.run (by simp [soloStep, hst]) (fun _ h => upd_other _ _ h) hi, hfree, hexcl, ?_, ?_⟩⟩
    · intro b hb; by_cases hba : b = a
      · exact absurd (hba ▸ hwa) (hb.1 i hi).2
      · obtain ⟨h1, h2⟩ := hI.atom b hb; dsimp only at h1
        exact ⟨by show upd m a v b = _; rw [upd_other _ _ hba, h1]; simp only [upd_eff_other hba],
          fun j hj f hf x => by rw [upd_eff_other hba]; exact h2 j hj f hf x⟩
    · intro b hb; by_cases hba : b = a
      · subst hba
        have hwi : WroteBy step m0 (init i) (upd K i (K i + 1) i) b := by rw [upd_same, wroteBy_succ hrun]; exact .inr ⟨v, n, hst⟩
        exact ⟨fun hn => absurd hwi (hn i hi), fun _ => ⟨i, hi, hwi, by show upd m b v b = _; simp⟩⟩
      · exact last_frame hrun (fun _ _ h => by rw [hst] at h; cases h; exact hba rfl)
          (upd_other _ _ hba) (fun _ => upd_eff_other hba) (hI.last b hb)
  | @rmw S m i a f k hi hst =>
    have hrun := hI.run i hi; have hua : Rmws step m0 (init i) a := ⟨K i, S i, G i, f, k, hrun, hst⟩
    have hupd : Upd step ids init m0 a f := ⟨i, hi, K i, S i, G i, k, hrun, hst⟩
    have hk : k (m a) = k (G i a (m0 a)) := by
      rcases hsafe a with hx | hx | hx
      · rw [show m a = G i a (m0 a) from hI.excl a hx i hi (.inr hua)]
      · exact hx.2.1 i hi _ _ _ _ _ hrun hst _ _
      · exact absurd hua (hx.1 i hi).2
    obtain ⟨hfree, hexcl⟩ := inv_mod_free_excl hI hi (.inr hua) (v' := f (m a)) (e := f ∘ G i a)
      fun hx => by simp [show m a = G i a (m0 a) from hI.excl a hx i hi (.inr hua)]
    refine ⟨upd K i (K i + 1), upd G i (upd (G i) a (f ∘ G i a)),
      ⟨inv_run_upd hI.run (by simp [soloStep, hst, hk]) (fun _ h => upd_other _ _ h) hi, hfree, hexcl, ?_, ?_⟩⟩
    · intro b hb; obtain ⟨h1, h2⟩ := hI.atom b hb; dsimp only at h1
      by_cases hba : b = a
      · subst hba; refine ⟨?_, fun j hj f' hf' x => ?_⟩
        · show upd m b (f (m b)) b = _; rw [upd_same, h1]
          have hfun : (fun j => upd G i (upd (G i) b (f ∘ G i b)) j b) = upd (fun j => G j b) i (f ∘ G i b) :=
            funext fun j => by by_cases hji : j = i <;> simp [upd, hji]
          rw [hfun, compAll_upd (nodup_dedup ids) (mem_dedup.mpr hi) (fun j hj x => h2 j (mem_dedup.mp hj) f hupd x)]; rfl
        · by_cases hji : j = i
          · subst hji; simp only [upd_same, Function.comp]; rw [hb.2.2 f' f hf' hupd, h2 j hj f' hf' x]
          · rw [upd_other _ _ hji]; exact h2 j hj f' hf' x
      · exact ⟨by show upd m a _ b = _; rw [upd_other _ _ hba, h1]; simp only [upd_eff_other hba],
          fun j hj f' hf' x => by rw [upd_eff_other hba]; exact h2 j hj f' hf' x⟩
    · intro b hb; by_cases hba : b = a
      · exact absurd (hba ▸ hua) (hb.1 i hi).2
      · exact last_frame hrun (fun _ _ h => by rw [hst] at h; cases h)
          (upd_other _ _ hba) (fun _ => upd_eff_other hba) (hI.last b hb)

theorem inv_reach (hsafe : Safe step ids init m0) {c : Config σ α V ι}
    (h : Reach step ids (init, m0) c) : Inv step ids init m0 c := by
  induction h with | refl => exact inv_init | tail _ hs ih => exact inv_step hsafe ih hs

theorem atomic_final_unique (hsafe : Safe step ids init m0) {c d : Config σ α V ι}
    (hc : Reach step ids (init, m0) c) (hcd : Done step ids c)
    (hd : Reach step ids (init, m0) d) (hdd : Done step ids d) :
    (∀ i ∈ ids, c.1 i = d.1 i) ∧ c.2 = d.2 := by
  obtain ⟨K, G, hI⟩ := inv_reach hsafe hc; obtain ⟨K', G', hJ⟩ := inv_reach hsafe hd
  have hfin : ∀ i ∈ ids, K i = K' i ∧ c.1 i = d.1 i ∧ G i = G' i := fun i hi =>
    halt_unique (hI.run i hi) (hcd i hi) (hJ.run i hi) (hdd i hi)
  refine ⟨fun i hi => (hfin i hi).2.1, funext fun a => ?_⟩
  by_cases hm : ∃ i ∈ ids, Mods step m0 (init i) a
  · obtain ⟨i, hi, hmi⟩ := hm
    rcases hsafe a with hx | hx | hx
    · rw [hI.excl a hx i hi hmi, hJ.excl a hx i hi hmi, (hfin i hi).2.2]
    · rw [(hI.atom a hx).1, (hJ.atom a hx).1, compAll_congr fun j hj => by rw [(hfin j (mem_dedup.mp hj)).2.2]]
    · obtain ⟨_, v, hv⟩ := id hx
      have hwi := hmi.elim id fun h => absurd h (hx.1 i hi).2
      have key : ∀ (K : ι → Nat) (G : ι → α → V → V) (e : Config σ α V ι), InvKG step ids init m0 K G e → Done step ids e → e.2 a = v :=
        fun _ _ _ hE hed => let ⟨j, hj, hwj, he⟩ := (hE.last a hx).2 ⟨i, hi, wroteBy_of_halt (hE.run i hi) (hed i hi) hwi⟩
          he ▸ hv j hj (wroteBy_writes hwj) _ _ _ (hE.run j hj) (hed j hj)
      rw [key K G c hI hcd, key K' G' d hJ hdd]
  · have hn : ∀ i ∈ ids, ¬ Mods step m0 (init i) a := fun i hi h => hm ⟨i, hi, h⟩
    rw [hI.free a hn, hJ.free a hn]

theorem lastSame_of_same_value {a : α} {v : V}
    (hnr : ∀ i ∈ ids, ¬ Reads step m0 (init i) a ∧ ¬ Rmws step m0 (init i) a)
    (hv : ∀ i ∈ ids, ∀ j s g v' n, run step m0 (init i) j = some (s, g) → step s = .wr a v' n → v' = v) :
    LastSame step ids init m0 a := by
  refine ⟨hnr, v, fun i hi hw j s g hj hh => ?_⟩
  have inv : ∀ {j : Nat} {s : σ} {g : α → V → V}, run step m0 (init i) j = some (s, g) →
      WroteBy step m0 (init i) j a → g a = fun _ => v := by
    intro j; induction j with
    | zero => intro _ _ _ ⟨_, hj, _⟩; exact absurd hj (Nat.not_lt_zero _)
    | succ j ih =>
      intro _ _ h hwb; obtain ⟨s', g', hj', hst⟩ := run_succ_inv h; rw [wroteBy_succ hj'] at hwb; simp only [soloStep] at hst
      cases hs : step s' with
      | rd _ _ => rw [hs] at hst; cases hst; exact ih hj' (hwb.resolve_right fun ⟨_, _, h⟩ => by rw [hs] at h; cases h)
      | wr b v' _ =>
        rw [hs] at hst; cases hst
        by_cases hba : a = b
        · subst hba; rw [upd_same, hv i hi _ _ _ _ _ hj' hs]
        · rw [upd_other _ _ hba]; exact ih hj' (hwb.resolve_right fun ⟨_, _, h⟩ => by rw [hs] at h; cases h; exact hba rfl)
      | rmw b f k =>
        rw [hs] at hst; cases hst
        rw [upd_other _ _ (show a ≠ b from fun he => (hnr i hi).2 ⟨j, s', g', f, k, hj', he ▸ hs⟩)]
        exact ih hj' (hwb.resolve_right fun ⟨_, _, h⟩ => by rw [hs] at h; cases h)
      | halt => rw [hs] at hst; cases hst
  rw [inv hj (wroteBy_of_halt hj hh hw)]

theorem op_upd_comm (op : V → V → V) (hcomm : ∀ x y, op x y = op y x)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z)) (c c' x : V) :
    op (op x c') c = op (op x c) c' := by rw [hassoc, hcomm c' c, ← hassoc]

theorem atomicOK_of_op {a : α} (op : V → V → V) (hcomm : ∀ x y, op x y = op y x)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hnrw : ∀ i ∈ ids, ¬ Reads step m0 (init i) a ∧ ¬ Writes step m0 (init i) a)
    (hk : ∀ i ∈ ids, ∀ j s g f k, run step m0 (init i) j = some (s, g) → step s = .rmw a f k → ∀ x y, k x = k y)
    (hop : ∀ f, Upd step ids init m0 a f → ∃ c, f = fun x => op x c) :
    AtomicOK step ids init m0 a :=
  ⟨hnrw, hk, fun f f' hf hf' x => let ⟨c, hc⟩ := hop f hf; let ⟨c', hc'⟩ := hop f' hf'; hc ▸ hc' ▸ op_upd_comm op hcomm hassoc c c' x⟩

end Interleaving

inductive AOp where | add | and | or | xor | umin | umax | smin | smax

def AOp.eval : AOp → BitVec 32 → BitVec 32 → BitVec 32
  | .add, x, y => x + y | .and, x, y => x &&& y | .or, x, y => x ||| y | .xor, x, y => x ^^^ y
  | .umin, x, y => if x.toNat ≤ y.toNat then x else y
  | .umax, x, y => if x.toNat ≤ y.toNat then y else x
  | .smin, x, y => if x.toInt ≤ y.toInt then x else y
  | .smax, x, y => if x.toInt ≤ y.toInt then y else x

theorem AOp.comm (o : AOp) (x y : BitVec 32) : o.eval x y = o.eval y x := by
  cases o <;> simp only [AOp.eval]
  · exact BitVec.add_comm x y
  · exact BitVec.and_comm x y
  · exact BitVec.or_comm x y
  · exact BitVec.xor_comm x y
  all_goals grind [BitVec.eq_of_toNat_eq, BitVec.eq_of_toInt_eq]

theorem AOp.assoc (o : AOp) (x y z : BitVec 32) :
    o.eval (o.eval x y) z = o.eval x (o.eval y z) := by
  cases o <;> simp only [AOp.eval]
  · exact BitVec.add_assoc x y z
  · exact BitVec.and_assoc x y z
  · exact BitVec.or_assoc x y z
  · exact BitVec.xor_assoc x y z
  all_goals grind [BitVec.eq_of_toNat_eq, BitVec.eq_of_toInt_eq]

namespace Example
def prog : Option Nat → AAct (Option Nat) Unit Nat | none => .rmw () (· + 1) some | some _ => .halt
def ids : List Bool := [false, true]

theorem reach2 (first : Bool) :
    Reach prog ids ((fun _ => none), (fun _ => 0))
      (upd (upd (fun _ => none) first (some 0)) (!first) (some 1), upd (upd (fun _ => 0) () 1) () 2) :=
  Reach.tail (Reach.tail (Reach.refl _) (IStep.rmw (a := ()) (f := (· + 1)) (k := some) (by cases first <;> simp [ids]) rfl))
    (IStep.rmw (a := ()) (f := (· + 1)) (k := some) (by cases first <;> simp [ids]) (by cases first <;> rfl))
end Example

theorem rmw_old_values_differ :
    ∃ c d : Config (Option Nat) Unit Nat Bool,
      Reach Example.prog Example.ids ((fun _ => none), (fun _ => 0)) c ∧ Done Example.prog Example.ids c ∧
      Reach Example.prog Example.ids ((fun _ => none), (fun _ => 0)) d ∧ Done Example.prog Example.ids d ∧
      c.2 = d.2 ∧ c.1 false = some 0 ∧ d.1 false = some 1 :=
  ⟨_, _, Example.reach2 false, fun i _ => by cases i <;> rfl, Example.reach2 true, fun i _ => by cases i <;> rfl, rfl, rfl, rfl⟩

end AIRLean.Atomics
