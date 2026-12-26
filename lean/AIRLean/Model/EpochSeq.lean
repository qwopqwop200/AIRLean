import AIRLean.Model.Epoch

/-!
# What the interpreter checks is enough

The interpreter does not compute solo footprints from the epoch-start memory. It runs the
threads of an epoch **sequentially** on shared memory (thread 1 to completion, then thread 2,
...) and records each thread's accesses *in that run*. It reports a race when one thread writes
an address that another thread read or wrote.

`seq_sound` shows that when this measured check passes:
* the epoch is data-race free in the sense of `Epoch.DRF` (solo footprints), and
* the memory the interpreter ends with is the memory of **every** complete interleaving.

So a race-free verdict and the interpreter's output hold for all schedules, not just the one
it ran.
-/

namespace AIRLean.Epoch

universe u v
variable {σ α V ι : Type u} [DecidableEq α] [DecidableEq ι]

section
variable (step : σ → Act σ α V)

/-- A solo run only changes the addresses it writes. -/
theorem soloN_frame {c : σ × (α → V)} :
    ∀ {k : Nat} {t : σ} {M' : α → V}, soloN step k c = some (t, M') →
      ∀ a, ¬ Writes step c a → M' a = c.2 a
  | 0, _, _, h, _, _ => by simp [soloN] at h; subst h; rfl
  | k + 1, _, _, h, a, hna => by
    simp only [soloN, Option.bind_eq_some_iff] at h
    obtain ⟨⟨t0, M0⟩, hk, hst⟩ := h
    simp only [soloStep] at hst
    cases hs : step t0 with
    | rd _ _ => rw [hs] at hst; cases hst; exact soloN_frame hk a hna
    | wr a' v n =>
      rw [hs] at hst; cases hst
      have hne : a ≠ a' := fun he => hna ⟨k, t0, M0, v, _, hk, he ▸ hs⟩
      rw [upd_other _ _ hne]; exact soloN_frame hk a hna
    | halt => rw [hs] at hst; cases hst

/-- Two solo runs from the same state whose memories agree outside `X`, where the first run
never touches `X`, take the same steps and keep agreeing outside `X`. -/
theorem soloN_agree {s : σ} {M M' : α → V} (X : α → Prop)
    (hag : ∀ a, ¬ X a → M a = M' a)
    (hnx : ∀ a, (Reads step (s, M) a ∨ Writes step (s, M) a) → ¬ X a) :
    ∀ k, (soloN step k (s, M) = none ∧ soloN step k (s, M') = none) ∨
      ∃ t N N', soloN step k (s, M) = some (t, N) ∧ soloN step k (s, M') = some (t, N') ∧
        ∀ a, ¬ X a → N a = N' a := by
  intro k
  induction k with
  | zero => exact Or.inr ⟨s, M, M', rfl, rfl, hag⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨t, N, N', h1, h2, hNN⟩
    · left; simp [soloN, h1, h2]
    · simp only [soloN, h1, h2, Option.bind, soloStep]
      cases hs : step t with
      | rd a kk =>
        have hr : Reads step (s, M) a := ⟨k, t, N, kk, h1, hs⟩
        have hxa : ¬ X a := hnx a (Or.inl hr)
        right; refine ⟨kk (N a), N, N', rfl, ?_, hNN⟩
        rw [hNN a hxa]
      | wr a v n =>
        right; refine ⟨n, upd N a v, upd N' a v, rfl, rfl, ?_⟩
        intro b hb
        by_cases hba : b = a
        · subst hba; simp
        · rw [upd_other _ _ hba, upd_other _ _ hba]; exact hNN b hb
      | halt => left; exact ⟨rfl, rfl⟩

/-- Under the hypotheses of `soloN_agree`, both runs have the same footprint. -/
theorem footprint_agree {s : σ} {M M' : α → V} (X : α → Prop)
    (hag : ∀ a, ¬ X a → M a = M' a)
    (hnx : ∀ a, (Reads step (s, M) a ∨ Writes step (s, M) a) → ¬ X a) (a : α) :
    (Reads step (s, M) a ↔ Reads step (s, M') a) ∧
      (Writes step (s, M) a ↔ Writes step (s, M') a) := by
  have ag := soloN_agree step X hag hnx
  have tr : ∀ {P : σ → Prop}, (∃ j t N, soloN step j (s, M) = some (t, N) ∧ P t) ↔
      (∃ j t N', soloN step j (s, M') = some (t, N') ∧ P t) := fun {P} =>
    ⟨fun ⟨j, t, N, hj, hp⟩ => by
      rcases ag j with ⟨h1, _⟩ | ⟨_, _, N', h1, h2, _⟩ <;> rw [hj] at h1 <;> cases h1; exact ⟨j, t, N', h2, hp⟩,
     fun ⟨j, t, N', hj, hp⟩ => by
      rcases ag j with ⟨_, h2⟩ | ⟨_, N, _, h1, h2, _⟩ <;> rw [hj] at h2 <;> cases h2; exact ⟨j, t, N, h1, hp⟩⟩
  exact ⟨⟨fun ⟨j, t, N, kk, hj, hs⟩ => let ⟨j', t', N', h', kk', hs'⟩ := (tr (P := fun t => ∃ kk, step t = .rd a kk)).mp ⟨j, t, N, hj, kk, hs⟩; ⟨j', t', N', kk', h', hs'⟩,
          fun ⟨j, t, N, kk, hj, hs⟩ => let ⟨j', t', N', h', kk', hs'⟩ := (tr (P := fun t => ∃ kk, step t = .rd a kk)).mpr ⟨j, t, N, hj, kk, hs⟩; ⟨j', t', N', kk', h', hs'⟩⟩,
         ⟨fun ⟨j, t, N, v, n, hj, hs⟩ => let ⟨j', t', N', h', v', n', hs'⟩ := (tr (P := fun t => ∃ v n, step t = .wr a v n)).mp ⟨j, t, N, hj, v, n, hs⟩; ⟨j', t', N', v', n', h', hs'⟩,
          fun ⟨j, t, N, v, n, hj, hs⟩ => let ⟨j', t', N', h', v', n', hs'⟩ := (tr (P := fun t => ∃ v n, step t = .wr a v n)).mpr ⟨j, t, N, hj, v, n, hs⟩; ⟨j', t', N', v', n', h', hs'⟩⟩⟩

end

theorem upd_upd {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) (b : β) (c d : γ) :
    upd (upd f b c) b d = upd f b d := by
  funext x; by_cases h : x = b <;> simp [upd, h]

theorem upd_eq_self {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) (b : β) :
    upd f b (f b) = f := by
  funext x; by_cases h : x = b <;> simp [upd, h]

section
variable (step : σ → Act σ α V) (ids : List ι)

theorem Reach.trans {c d e : Config σ α V ι} (h1 : Reach step ids c d) (h2 : Reach step ids d e) :
    Reach step ids c e := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Reach.tail ih hs

/-- Interleaving steps of a thread whose state was just updated. -/
theorem istep_rd' {S : ι → σ} {m : α → V} {i : ι} {t0 : σ} {a : α} {kk : V → σ}
    (hi : i ∈ ids) (hs : step t0 = .rd a kk) :
    IStep step ids (upd S i t0, m) (upd S i (kk (m a)), m) := by
  have := IStep.rd (step := step) (ids := ids) (S := upd S i t0) (m := m) (a := a) (k := kk) hi (by simp [upd, hs])
  rwa [upd_upd] at this

theorem istep_wr' {S : ι → σ} {m : α → V} {i : ι} {t0 : σ} {a : α} {v : V} {n : σ}
    (hi : i ∈ ids) (hs : step t0 = .wr a v n) :
    IStep step ids (upd S i t0, m) (upd S i n, upd m a v) := by
  have := IStep.wr (step := step) (ids := ids) (S := upd S i t0) (m := m) (a := a) (v := v) (n := n) hi (by simp [upd, hs])
  rwa [upd_upd] at this

/-- A thread running alone on the shared memory is an interleaving. -/
theorem solo_reach {S : ι → σ} {m : α → V} {i : ι} (hi : i ∈ ids) :
    ∀ {k : Nat} {t : σ} {m' : α → V}, soloN step k (S i, m) = some (t, m') →
      Reach step ids (S, m) (upd S i t, m')
  | 0, _, _, h => by simp [soloN] at h; obtain ⟨rfl, rfl⟩ := h; rw [upd_eq_self]; exact Reach.refl _
  | k + 1, _, _, h => by
    simp only [soloN, Option.bind_eq_some_iff] at h
    obtain ⟨⟨t0, m0'⟩, hk, hst⟩ := h
    simp only [soloStep] at hst
    have hr := solo_reach hi hk
    cases hs : step t0 with
    | rd _ _ => rw [hs] at hst; cases hst; exact Reach.tail hr (istep_rd' step ids hi hs)
    | wr _ _ _ => rw [hs] at hst; cases hst; exact Reach.tail hr (istep_wr' step ids hi hs)
    | halt => rw [hs] at hst; cases hst

variable (init : ι → σ)

/-- The interpreter's schedule: threads of the list run to completion one after another, each
starting at its initial state. `starts` records the memory each thread started from. -/
inductive Seq : List ι → (α → V) → List (ι × (α → V)) → (α → V) → Prop
  | nil (M : α → V) : Seq [] M [] M
  | cons {i : ι} {rest : List ι} {M M1 M2 : α → V} {k : Nat} {s : σ}
      {starts : List (ι × (α → V))} :
      soloN step k (init i, M) = some (s, M1) → step s = .halt →
      Seq rest M1 starts M2 → Seq (i :: rest) M ((i, M) :: starts) M2

/-- The race check the interpreter performs, on the footprints it measured. -/
def SeqDRF (starts : List (ι × (α → V))) : Prop :=
  ∀ p ∈ starts, ∀ q ∈ starts, p.1 ≠ q.1 → ∀ a,
    Writes step (init p.1, p.2) a →
      ¬ Reads step (init q.1, q.2) a ∧ ¬ Writes step (init q.1, q.2) a

omit [DecidableEq ι] in
theorem seq_ids {l : List ι} {M M' : α → V} {starts : List (ι × (α → V))}
    (h : Seq step init l M starts M') : starts.map Prod.fst = l := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

omit [DecidableEq ι] in
theorem seq_mem {l : List ι} {M M' : α → V} {starts : List (ι × (α → V))}
    (h : Seq step init l M starts M') {i : ι} (hi : i ∈ l) : ∃ Mi, (i, Mi) ∈ starts := by
  have := seq_ids step init h
  rw [← this] at hi
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hi
  exact ⟨p.2, by rw [← he]; exact hp⟩

omit [DecidableEq ι] in
/-- Each thread's start memory agrees with the epoch-start memory except where some *other*
thread wrote (as measured). -/
theorem seq_start_agree {l : List ι} {M M' : α → V} {starts : List (ι × (α → V))}
    (hnd : l.Nodup) (h : Seq step init l M starts M') :
    ∀ p ∈ starts, ∀ a, (∀ q ∈ starts, q.1 ≠ p.1 → ¬ Writes step (init q.1, q.2) a) →
      p.2 a = M a := by
  induction h with
  | nil => intro p hp; cases hp
  | @cons i rest M M1 M2 k s starts hk hh hrest ih =>
    intro p hp a hno
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hi_notin : i ∉ rest := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp hp with hpe | hpin
    · subst hpe; rfl
    · have hpne : p.1 ≠ i := by
        intro he
        apply hi_notin
        rw [← he, ← seq_ids step init hrest]
        exact List.mem_map.mpr ⟨p, hpin, rfl⟩
      have h1 : p.2 a = M1 a :=
        ih hnd' p hpin a (fun q hq hqp => hno q (List.mem_cons_of_mem _ hq) hqp)
      have hnw : ¬ Writes step (init i, M) a := hno (i, M) List.mem_cons_self (Ne.symm hpne)
      rw [h1]; exact soloN_frame step hk a hnw

/-- The sequential schedule is an interleaving that ends with every listed thread halted. -/
theorem seq_reach {l : List ι} {M M' : α → V} {starts : List (ι × (α → V))}
    (hnd : l.Nodup) (hsub : ∀ i ∈ l, i ∈ ids) (h : Seq step init l M starts M') :
    ∀ S : ι → σ, (∀ i ∈ l, S i = init i) →
      ∃ S', Reach step ids (S, M) (S', M') ∧ (∀ i ∈ l, step (S' i) = .halt) ∧
        (∀ i, i ∉ l → S' i = S i) := by
  induction h with
  | nil M => intro S _; exact ⟨S, Reach.refl _, ⟨(fun _ h => nomatch h), fun _ _ => rfl⟩⟩
  | @cons i rest M M1 M2 k s starts hk hh hrest ih =>
    intro S hS
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hi_notin : i ∉ rest := (List.nodup_cons.mp hnd).1
    have hSi : S i = init i := hS i List.mem_cons_self
    have hk' : soloN step k (S i, M) = some (s, M1) := by rw [hSi]; exact hk
    have r1 := solo_reach step ids (hsub i List.mem_cons_self) hk'
    obtain ⟨S', r2, hdone, hrestS⟩ :=
      ih hnd' (fun j hj => hsub j (List.mem_cons_of_mem _ hj)) (upd S i s)
        (fun j hj => by
          have hji : j ≠ i := fun he => hi_notin (he ▸ hj)
          rw [upd_other _ _ hji]; exact hS j (List.mem_cons_of_mem _ hj))
    refine ⟨S', Reach.trans step ids r1 r2, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with he | hjr
      · subst he; rw [hrestS j hi_notin]; simpa using hh
      · exact hdone j hjr
    · intro j hj
      have hji : j ≠ i := fun he => hj (he ▸ List.mem_cons_self)
      rw [hrestS j (fun h => hj (List.mem_cons_of_mem _ h)), upd_other _ _ hji]

/-- **Soundness of the interpreter's race check.** If the threads of an epoch, run one after
another from `m0`, have pairwise disjoint measured footprints (no address written by one thread
is read or written by another), then the epoch is `DRF`, and every complete interleaving ends
with exactly the memory the sequential run produced. -/
theorem seq_sound (m0 : α → V) {starts : List (ι × (α → V))} {M : α → V}
    (hnd : ids.Nodup) (hseq : Seq step init ids m0 starts M) (hdrf : SeqDRF step init starts) :
    DRF step ids init m0 ∧
      ∀ c, Reach step ids (init, m0) c → Done step ids c → c.2 = M := by
  -- measured footprints equal solo footprints
  have hfp : ∀ p ∈ starts, ∀ a,
      (Reads step (init p.1, m0) a ↔ Reads step (init p.1, p.2) a) ∧
        (Writes step (init p.1, m0) a ↔ Writes step (init p.1, p.2) a) := by
    intro p hp a
    let X : α → Prop := fun b => ∃ q ∈ starts, q.1 ≠ p.1 ∧ Writes step (init q.1, q.2) b
    have hag : ∀ b, ¬ X b → p.2 b = m0 b := fun b hb =>
      seq_start_agree step init hnd hseq p hp b (fun q hq hqp hw => hb ⟨q, hq, hqp, hw⟩)
    have hnx : ∀ b, (Reads step (init p.1, p.2) b ∨ Writes step (init p.1, p.2) b) → ¬ X b := by
      rintro b hb ⟨q, hq, hqp, hw⟩
      obtain ⟨hnr, hnw⟩ := hdrf q hq p hp hqp b hw
      cases hb with
      | inl h => exact hnr h
      | inr h => exact hnw h
    have := footprint_agree step X hag hnx a
    exact ⟨this.1.symm, this.2.symm⟩
  have hDRF : DRF step ids init m0 := by
    intro i hi j hj hij a hw
    obtain ⟨Mi, hMi⟩ := seq_mem step init hseq hi
    obtain ⟨Mj, hMj⟩ := seq_mem step init hseq hj
    have hw' : Writes step (init i, Mi) a := ((hfp (i, Mi) hMi a).2).mp hw
    obtain ⟨hnr, hnw⟩ := hdrf (i, Mi) hMi (j, Mj) hMj hij a hw'
    exact ⟨fun hr => hnr (((hfp (j, Mj) hMj a).1).mp hr),
           fun hw2 => hnw (((hfp (j, Mj) hMj a).2).mp hw2)⟩
  refine ⟨hDRF, ?_⟩
  intro c hc hdone
  obtain ⟨S', hreach, hhalt, _⟩ :=
    seq_reach step ids init hnd (fun i hi => hi) hseq init (fun _ _ => rfl)
  exact ((final_unique step ids init m0 hDRF hc hdone hreach hhalt).2)

end

end AIRLean.Epoch
