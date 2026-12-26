import AIRLean.Model.Epoch

/-! # Soundness of sequential epoch race check (`seq_sound`) -/

namespace AIRLean.Epoch

universe u v
variable {σ α V ι : Type u} [DecidableEq α] [DecidableEq ι]

section
variable (step : σ → Act σ α V)

theorem soloN_frame {c : σ × (α → V)} :
    ∀ {k : Nat} {t : σ} {M' : α → V}, soloN step k c = some (t, M') →
      ∀ a, ¬ Writes step c a → M' a = c.2 a
  | 0, _, _, h, _, _ => by simp [soloN] at h; subst h; rfl
  | k + 1, _, _, h, a, hna => by
    simp only [soloN, Option.bind_eq_some_iff] at h
    obtain ⟨⟨t0, M0⟩, hk, hst⟩ := h; simp only [soloStep] at hst
    cases hs : step t0 with
    | rd _ _ => rw [hs] at hst; cases hst; exact soloN_frame hk a hna
    | wr a' v _ =>
      rw [hs] at hst; cases hst
      rw [upd_other _ _ (fun he => hna ⟨k, t0, M0, v, _, hk, he ▸ hs⟩)]; exact soloN_frame hk a hna
    | halt => rw [hs] at hst; cases hst

theorem soloN_agree {s : σ} {M M' : α → V} (X : α → Prop)
    (hag : ∀ a, ¬ X a → M a = M' a)
    (hnx : ∀ a, (Reads step (s, M) a ∨ Writes step (s, M) a) → ¬ X a) :
    ∀ k, (soloN step k (s, M) = none ∧ soloN step k (s, M') = none) ∨
      ∃ t N N', soloN step k (s, M) = some (t, N) ∧ soloN step k (s, M') = some (t, N') ∧
        ∀ a, ¬ X a → N a = N' a := fun k => by
  induction k with
  | zero => exact .inr ⟨s, M, M', rfl, rfl, hag⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨t, N, N', h1, h2, hNN⟩
    · exact .inl ⟨by simp [soloN, h1], by simp [soloN, h2]⟩
    · simp only [soloN, h1, h2, Option.bind, soloStep]
      cases hs : step t with
      | rd a kk => exact .inr ⟨kk (N a), N, N', rfl, by rw [hNN a (hnx a (.inl ⟨k, t, N, kk, h1, hs⟩))], hNN⟩
      | wr a v n =>
        exact .inr ⟨n, upd N a v, upd N' a v, rfl, rfl, fun b hb => by
          by_cases hba : b = a <;> simp [upd, hba]; exact hNN b hb⟩
      | halt => exact .inl ⟨rfl, rfl⟩

theorem footprint_agree {s : σ} {M M' : α → V} (X : α → Prop)
    (hag : ∀ a, ¬ X a → M a = M' a)
    (hnx : ∀ a, (Reads step (s, M) a ∨ Writes step (s, M) a) → ¬ X a) (a : α) :
    (Reads step (s, M) a ↔ Reads step (s, M') a) ∧
      (Writes step (s, M) a ↔ Writes step (s, M') a) := by
  have ag := soloN_agree step X hag hnx
  have tr : ∀ {P : σ → Prop}, (∃ j t N, soloN step j (s, M) = some (t, N) ∧ P t) ↔
      (∃ j t N', soloN step j (s, M') = some (t, N') ∧ P t) := fun {P} =>
    ⟨fun ⟨j, t, N, hj, hp⟩ => by rcases ag j with ⟨h1, _⟩ | ⟨_, _, N', h1, h2, _⟩ <;> rw [hj] at h1 <;> cases h1; exact ⟨j, t, N', h2, hp⟩,
     fun ⟨j, t, N', hj, hp⟩ => by rcases ag j with ⟨_, h2⟩ | ⟨_, N, _, h1, h2, _⟩ <;> rw [hj] at h2 <;> cases h2; exact ⟨j, t, N, h1, hp⟩⟩
  exact ⟨⟨fun ⟨j, t, N, kk, hj, hs⟩ => let ⟨j', t', N', h', kk', hs'⟩ := (tr (P := fun t => ∃ kk, step t = .rd a kk)).mp ⟨j, t, N, hj, kk, hs⟩; ⟨j', t', N', kk', h', hs'⟩,
          fun ⟨j, t, N, kk, hj, hs⟩ => let ⟨j', t', N', h', kk', hs'⟩ := (tr (P := fun t => ∃ kk, step t = .rd a kk)).mpr ⟨j, t, N, hj, kk, hs⟩; ⟨j', t', N', kk', h', hs'⟩⟩,
         ⟨fun ⟨j, t, N, v, n, hj, hs⟩ => let ⟨j', t', N', h', v', n', hs'⟩ := (tr (P := fun t => ∃ v n, step t = .wr a v n)).mp ⟨j, t, N, hj, v, n, hs⟩; ⟨j', t', N', v', n', h', hs'⟩,
          fun ⟨j, t, N, v, n, hj, hs⟩ => let ⟨j', t', N', h', v', n', hs'⟩ := (tr (P := fun t => ∃ v n, step t = .wr a v n)).mpr ⟨j, t, N, hj, v, n, hs⟩; ⟨j', t', N', v', n', h', hs'⟩⟩⟩

end

theorem upd_upd {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) (b : β) (c d : γ) :
    upd (upd f b c) b d = upd f b d := funext fun x => by by_cases h : x = b <;> simp [upd, h]

theorem upd_eq_self {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) (b : β) :
    upd f b (f b) = f := funext fun x => by by_cases h : x = b <;> simp [upd, h]

section
variable (step : σ → Act σ α V) (ids : List ι)

theorem Reach.trans {c d e : Config σ α V ι} (h1 : Reach step ids c d) (h2 : Reach step ids d e) :
    Reach step ids c e := by
  induction h2 with | refl => exact h1 | tail _ hs ih => exact Reach.tail ih hs

theorem istep_rd' {S : ι → σ} {m : α → V} {i : ι} {t0 : σ} {a : α} {kk : V → σ}
    (hi : i ∈ ids) (hs : step t0 = .rd a kk) :
    IStep step ids (upd S i t0, m) (upd S i (kk (m a)), m) := by
  simpa [upd_upd] using IStep.rd (step := step) (ids := ids) (S := upd S i t0) (m := m) hi (by simp [upd, hs])

theorem istep_wr' {S : ι → σ} {m : α → V} {i : ι} {t0 : σ} {a : α} {v : V} {n : σ}
    (hi : i ∈ ids) (hs : step t0 = .wr a v n) :
    IStep step ids (upd S i t0, m) (upd S i n, upd m a v) := by
  simpa [upd_upd] using IStep.wr (step := step) (ids := ids) (S := upd S i t0) (m := m) hi (by simp [upd, hs])

theorem solo_reach {S : ι → σ} {m : α → V} {i : ι} (hi : i ∈ ids) :
    ∀ {k : Nat} {t : σ} {m' : α → V}, soloN step k (S i, m) = some (t, m') →
      Reach step ids (S, m) (upd S i t, m')
  | 0, _, _, h => by simp [soloN] at h; obtain ⟨rfl, rfl⟩ := h; rw [upd_eq_self]; exact Reach.refl _
  | k + 1, _, _, h => by
    simp only [soloN, Option.bind_eq_some_iff] at h
    obtain ⟨⟨t0, m0'⟩, hk, hst⟩ := h; simp only [soloStep] at hst
    have hr := solo_reach hi hk
    cases hs : step t0 with
    | rd _ _ => rw [hs] at hst; cases hst; exact Reach.tail hr (istep_rd' step ids hi hs)
    | wr _ _ _ => rw [hs] at hst; cases hst; exact Reach.tail hr (istep_wr' step ids hi hs)
    | halt => rw [hs] at hst; cases hst

variable (init : ι → σ)

inductive Seq : List ι → (α → V) → List (ι × (α → V)) → (α → V) → Prop
  | nil (M : α → V) : Seq [] M [] M
  | cons {i : ι} {rest : List ι} {M M1 M2 : α → V} {k : Nat} {s : σ}
      {starts : List (ι × (α → V))} :
      soloN step k (init i, M) = some (s, M1) → step s = .halt →
      Seq rest M1 starts M2 → Seq (i :: rest) M ((i, M) :: starts) M2

def SeqDRF (starts : List (ι × (α → V))) : Prop :=
  ∀ p ∈ starts, ∀ q ∈ starts, p.1 ≠ q.1 → ∀ a,
    Writes step (init p.1, p.2) a →
      ¬ Reads step (init q.1, q.2) a ∧ ¬ Writes step (init q.1, q.2) a

omit [DecidableEq ι] in
theorem seq_ids {l : List ι} {M M' : α → V} {starts : List (ι × (α → V))}
    (h : Seq step init l M starts M') : starts.map Prod.fst = l := by
  induction h with | nil => rfl | cons _ _ _ ih => simp [ih]

omit [DecidableEq ι] in
theorem seq_mem {l : List ι} {M M' : α → V} {starts : List (ι × (α → V))}
    (h : Seq step init l M starts M') {i : ι} (hi : i ∈ l) : ∃ Mi, (i, Mi) ∈ starts := by
  rw [← seq_ids step init h] at hi; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi; exact ⟨p.2, hp⟩

omit [DecidableEq ι] in
theorem seq_start_agree {l : List ι} {M M' : α → V} {starts : List (ι × (α → V))}
    (hnd : l.Nodup) (h : Seq step init l M starts M') :
    ∀ p ∈ starts, ∀ a, (∀ q ∈ starts, q.1 ≠ p.1 → ¬ Writes step (init q.1, q.2) a) →
      p.2 a = M a := by
  induction h with
  | nil => intro _ hp; cases hp
  | @cons i rest M M1 M2 k s starts hk _ hrest ih =>
    intro p hp a hno; obtain ⟨hi_notin, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | hpin
    · rfl
    · have hpne : p.1 ≠ i := fun he => hi_notin (he ▸ seq_ids step init hrest ▸ List.mem_map.mpr ⟨p, hpin, rfl⟩)
      rw [ih hnd' p hpin a (fun q hq hqp => hno q (List.mem_cons_of_mem _ hq) hqp)]
      exact soloN_frame step hk a (hno (i, M) List.mem_cons_self (Ne.symm hpne))

theorem seq_reach {l : List ι} {M M' : α → V} {starts : List (ι × (α → V))}
    (hnd : l.Nodup) (hsub : ∀ i ∈ l, i ∈ ids) (h : Seq step init l M starts M') :
    ∀ S : ι → σ, (∀ i ∈ l, S i = init i) →
      ∃ S', Reach step ids (S, M) (S', M') ∧ (∀ i ∈ l, step (S' i) = .halt) ∧
        (∀ i, i ∉ l → S' i = S i) := by
  induction h with
  | nil _ => intro S _; exact ⟨S, Reach.refl _, ⟨(fun _ h => nomatch h), fun _ _ => rfl⟩⟩
  | @cons i rest M M1 M2 k s starts hk hh hrest ih =>
    intro S hS; obtain ⟨hi_notin, hnd'⟩ := List.nodup_cons.mp hnd
    have r1 := solo_reach step ids (hsub i List.mem_cons_self) (hS i List.mem_cons_self ▸ hk)
    obtain ⟨S', r2, hdone, hrestS⟩ := ih hnd' (fun j hj => hsub j (List.mem_cons_of_mem _ hj)) (upd S i s)
      (fun j hj => by rw [upd_other _ _ (show j ≠ i from fun he => hi_notin (he ▸ hj))]; exact hS j (List.mem_cons_of_mem _ hj))
    refine ⟨S', Reach.trans step ids r1 r2, fun j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hjr
      · rw [hrestS j hi_notin]; simpa using hh
      · exact hdone j hjr
    · rw [hrestS j (fun h => hj (List.mem_cons_of_mem _ h)), upd_other _ _ (show j ≠ i from fun he => hj (he ▸ List.mem_cons_self))]

/-- **Soundness of the interpreter's race check.** -/
theorem seq_sound (m0 : α → V) {starts : List (ι × (α → V))} {M : α → V}
    (hnd : ids.Nodup) (hseq : Seq step init ids m0 starts M) (hdrf : SeqDRF step init starts) :
    DRF step ids init m0 ∧
      ∀ c, Reach step ids (init, m0) c → Done step ids c → c.2 = M := by
  have hfp : ∀ p ∈ starts, ∀ a,
      (Reads step (init p.1, m0) a ↔ Reads step (init p.1, p.2) a) ∧
        (Writes step (init p.1, m0) a ↔ Writes step (init p.1, p.2) a) := fun p hp a => by
    let X : α → Prop := fun b => ∃ q ∈ starts, q.1 ≠ p.1 ∧ Writes step (init q.1, q.2) b
    have h := footprint_agree step X
      (fun b hb => seq_start_agree step init hnd hseq p hp b fun q hq hqp hw => hb ⟨q, hq, hqp, hw⟩)
      (fun b hb ⟨q, hq, hqp, hw⟩ => hb.elim (hdrf q hq p hp hqp b hw).1 (hdrf q hq p hp hqp b hw).2) a
    exact ⟨h.1.symm, h.2.symm⟩
  have hDRF : DRF step ids init m0 := fun i hi j hj hij a hw => by
    obtain ⟨Mi, hMi⟩ := seq_mem step init hseq hi; obtain ⟨Mj, hMj⟩ := seq_mem step init hseq hj
    obtain ⟨hnr, hnw⟩ := hdrf (i, Mi) hMi (j, Mj) hMj hij a ((hfp (i, Mi) hMi a).2.mp hw)
    exact ⟨fun hr => hnr ((hfp (j, Mj) hMj a).1.mp hr), fun hw2 => hnw ((hfp (j, Mj) hMj a).2.mp hw2)⟩
  refine ⟨hDRF, fun c hc hdone => ?_⟩
  obtain ⟨_, hreach, hhalt, _⟩ := seq_reach step ids init hnd (fun _ hi => hi) hseq init (fun _ _ => rfl)
  exact (final_unique step ids init m0 hDRF hc hdone hreach hhalt).2

end

end AIRLean.Epoch
