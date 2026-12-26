import AIRLean.Hazard.CmdOrderDefs

/-!
# Ordering of GPU commands: completeness of `verdict` (`AIRLean.CmdOrder`)
-/

namespace AIRLean.CmdOrder

/-! ## Relations -/

theorem Star.trans {β : Type} {r : β → β → Prop} {a b c : β} (h1 : Star r a b) (h2 : Star r b c) : Star r a c := by
  induction h2 with | refl => exact h1 | tail _ hs ih => exact Star.tail ih hs

theorem Plus.trans {β : Type} {r : β → β → Prop} {a b c : β} (h1 : Plus r a b) (h2 : Plus r b c) : Plus r a c := by
  induction h2 with | single hs => exact Plus.tail h1 hs | tail _ hs ih => exact Plus.tail ih hs

theorem Star.single {β : Type} {r : β → β → Prop} {a b : β} (h : r a b) : Star r a b := Star.tail (Star.refl a) h

theorem Star.mono {β : Type} {r s : β → β → Prop} (hrs : ∀ a b, r a b → s a b) {a b : β} (h : Star r a b) : Star s a b := by
  induction h with | refl => exact Star.refl _ | tail _ hs ih => exact Star.tail ih (hrs _ _ hs)

theorem Star.head_cases {β : Type} {r : β → β → Prop} {a c : β} (h : Star r a c) :
    a = c ∨ ∃ b, r a b ∧ Star r b c := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hs ih => exact .inr (ih.elim (fun h => h ▸ ⟨_, hs, Star.refl _⟩) fun ⟨b, hab, hb⟩ => ⟨b, hab, Star.tail hb hs⟩)

/-! ## Lookup and `least` lemmas -/

theorem lookup_mem {β : Type} (l : List (Nat × β)) (k : Nat) (v : β) (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h; simp

theorem least_exists : ∀ (l : List Nat) (w v : Nat), v ∈ l → w ≤ v → ∃ m, least l w = some m
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | _ :: l, w, v, h, hwv => by
    unfold least; split
    · split <;> exact ⟨_, rfl⟩
    · exact (List.mem_cons.mp h).elim (by omega) fun h => least_exists l w v h hwv

theorem least_spec : ∀ (l : List Nat) (w v : Nat), least l w = some v → v ∈ l ∧ w ≤ v ∧ ∀ u ∈ l, w ≤ u → v ≤ u
  | [], _, _, h => by simp [least] at h
  | x :: l, w, v, h => by
    unfold least at h; split at h
    · split at h
      · rename_i u hu; obtain ⟨hu1, hu2, hu3⟩ := least_spec l w u hu; cases h
        exact ⟨by grind, by omega, fun y hy hwy =>
          (List.mem_cons.mp hy).elim (by omega) fun hy => Nat.le_trans (Nat.min_le_left _ _) (hu3 y hy hwy)⟩
      · rename_i hn; cases h
        exact ⟨List.mem_cons_self, ‹_›, fun y hy hwy =>
          (List.mem_cons.mp hy).elim (fun h => h ▸ Nat.le_refl _) fun hy =>
            let ⟨_, hm⟩ := least_exists l w y hy hwy; by rw [hn] at hm; cases hm⟩
    · obtain ⟨h1, h2, h3⟩ := least_spec l w v h
      exact ⟨List.mem_cons_of_mem _ h1, h2, fun y hy hwy => (List.mem_cons.mp hy).elim (by omega) (h3 y · hwy)⟩

section Verdict
variable (t : Trace) (mw : Op → Nat → Bool)

open Classical in
noncomputable def verdict (a b : Op) (u : Nat) : Verdict :=
  verdictR t mw (Star (GE t mw true)) (Star (GE t mw false)) a b u

end Verdict

/-! ## What the program can rely on -/

section Spec
variable (t : Trace) (mwR : Op → Nat → Bool)

def WaitEnc (bv : Bool) (ev v e : Nat) : Prop :=
  (∃ w ∈ t.waits, w.ev = ev ∧ Releases bv (vals t ev) v w.v ∧ EncAfter t e w.cb w.n) ∨
  (∃ w ∈ t.qWaits, w.ev = ev ∧ Releases bv (vals t ev) v w.v ∧ EncAfterQ t e w.q w.n)

def EventE (bv : Bool) (e1 e2 : Nat) : Prop := ∃ ev v, SigEnc t e1 ev v ∧ WaitEnc t bv ev v e2

def TPair (u q : Nat) (o1 o2 : Op) : Prop :=
  TUse t o1 u q ∧ TUse t o2 u q ∧ o1.enc ≠ o2.enc ∧ tkey t o1 < tkey t o2 ∧ (mwR o1 u = true ∨ mwR o2 u = true)

def SpecTracked (e1 e2 : Nat) : Prop := ∃ u q o1 o2, TPair t mwR u q o1 o2 ∧ o1.enc = e1 ∧ o2.enc = e2
def SpecGpu (bv : Bool) (e1 e2 : Nat) : Prop :=
  FenceE t e1 e2 ∨ EventE t bv e1 e2 ∨ MlxE t bv e1 e2 ∨ SpecTracked t mwR e1 e2

def StepTo (bv : Bool) (s e : Nat) : Prop := CommittedAt t e s ∨ ∃ ev v, StepEv t s ev v ∧ WaitEnc t bv ev v e

def HostE (tm : Nat → List Nat) (bv : Bool) (e1 e2 : Nat) : Prop :=
  ∃ i1 ∈ (t.enc e1).toList, ∃ h ∈ tm i1.cb, ∃ s ∈ stepTimes t, h < s ∧ StepTo t bv s e2

inductive SpecE (tm : Nat → List Nat) (bv : Bool) : Nat → Nat → Prop
  | gpu {e1 e2 : Nat} : SpecGpu t mwR bv e1 e2 → SpecE tm bv e1 e2
  | host {e1 e2 : Nat} : HostE t tm bv e1 e2 → SpecE tm bv e1 e2

inductive IntraE (u : Nat) : Op → Op → Prop
  | blit {a b : Op} {i : EncInfo} : a.enc = b.enc → t.enc a.enc = some i → i.compute = false → a.n < b.n → IntraE u a b
  | serial {a b : Op} {i : EncInfo} : a.enc = b.enc → t.enc a.enc = some i → i.concurrent = false → a.n < b.n → ¬ InCall t a b → IntraE u a b
  | barrier {a b : Op} {br : Barrier} : a.enc = b.enc → br ∈ t.barriers → br.enc = a.enc →
      a.n < br.n → br.n < b.n → br.m4 = false → (br.coversScope t u = true ∨ u ∈ br.res) → IntraE u a b
  | m4barrier {a b : Op} {br : Barrier} : a.enc = b.enc → br ∈ t.barriers → br.enc = a.enc →
      a.n < br.n → br.n < b.n → br.m4 = true → br.visOk = true →
      (br.after &&& a.stage) != 0 → (br.before &&& b.stage) != 0 →
      (∃ k, a.stage = 1 <<< k) → (∃ k, b.stage = 1 <<< k) → IntraE u a b

inductive OpE (tm : Nat → List Nat) (bv : Bool) (u : Nat) : Op → Op → Prop
  | intra {a b : Op} : IntraE t u a b → OpE tm bv u a b
  | cross {a b : Op} : a.enc ≠ b.enc → Plus (SpecE t mwR tm bv) a.enc b.enc → OpE tm bv u a b

end Spec

section Hyp
variable (t : Trace) (mw mwR : Op → Nat → Bool)

def OpWf : Prop := ∀ o ∈ t.ops, ∃ i ∈ (t.enc o.enc).toList, i.cb = o.cb
def DistinctN : Prop := ∀ o ∈ t.ops, ∀ o' ∈ t.ops, o.n = o'.n → o = o'
def Causal (tm : Nat → List Nat) : Prop :=
  ∀ s y, Star (GE t mw false) (.step s) (.enc y) → ∀ iy ∈ (t.enc y).toList, ∀ h ∈ tm iy.cb, s < h
def CommittedAfter (o : Op) : Prop := ∃ c ∈ (t.cb o.cb).toList, ∃ k ∈ c.commit.toList, o.n < k
def Acyclic (tm : Nat → List Nat) : Prop := ∀ e, ¬ Plus (SpecE t mwR tm false) e e

theorem eventsMonotonicB_host {h1 h2 : HostEv} (hm : eventsMonotonicB t = true)
    (h1m : h1 ∈ t.hostSig) (h2m : h2 ∈ t.hostSig) (hev : h1.ev = h2.ev) (hlt : h1.n < h2.n) :
    h1.v ≤ h2.v := by
  unfold eventsMonotonicB at hm; dsimp only at hm
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, decide_eq_false_iff_not, decide_eq_true_eq] at hm
  have h := (hm.1.1.1.1 h2 h2m).1.1 h1 h1m; grind

end Hyp

/-! ## Tracked resources -/

theorem exists_max {β : Type} (f : β → Nat) (P : β → Prop) :
    ∀ (l : List β), (∃ x ∈ l, P x) → ∃ m ∈ l, P m ∧ ∀ y ∈ l, P y → f y ≤ f m
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, ⟨x, hx, hPx⟩ => by
    by_cases hl : ∃ x ∈ l, P x
    · obtain ⟨m, hm, hPm, hmax⟩ := exists_max f P l hl
      by_cases ha : P a ∧ f m < f a
      · exact ⟨a, List.mem_cons_self, ha.1, fun y hy hPy =>
          (List.mem_cons.mp hy).elim (· ▸ Nat.le_refl _) (fun hy => Nat.le_trans (hmax y hy hPy) (Nat.le_of_lt ha.2))⟩
      · exact ⟨m, List.mem_cons_of_mem _ hm, hPm, fun y hy hPy =>
          (List.mem_cons.mp hy).elim (fun h => Nat.le_of_not_lt fun hlt => ha ⟨h ▸ hPy, h ▸ hlt⟩) (hmax y · hPy)⟩
    · exact ⟨a, List.mem_cons_self, (List.mem_cons.mp hx).elim (· ▸ hPx) fun hx' => absurd ⟨x, hx', hPx⟩ hl,
        fun y hy hPy => (List.mem_cons.mp hy).elim (· ▸ Nat.le_refl _) fun hy' => absurd ⟨y, hy', hPy⟩ hl⟩

section Tracked
variable (t : Trace) (mw : Op → Nat → Bool)

theorem n_lt_bnd : ∀ {l : List Op} {o : Op}, o ∈ l → o.n < l.foldr (fun o m => max (o.n + 1) m) 0
  | [], _, h => absurd h List.not_mem_nil
  | _ :: l, o, h => (List.mem_cons.mp h).elim (fun h => by simp [h]; omega) fun h => by have := n_lt_bnd h; simp; omega

theorem tkey_inj (hn : DistinctN t) {o o' : Op} (ho : o ∈ t.ops) (ho' : o' ∈ t.ops)
    (h : tkey t o = tkey t o') : o = o' := by
  have mod_eq : ∀ x ∈ t.ops, tkey t x % bnd t = x.n := fun x hx => by
    unfold tkey; rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (n_lt_bnd hx)
  exact hn o ho o' ho' (by rw [← mod_eq o ho, ← mod_eq o' ho', h])

theorem mem_bufs_of_useQ {o : Op} {u q : Nat} (h : q ∈ useQ t o u) : u ∈ o.bufs := by
  unfold useQ at h; split at h
  · split at h <;> simp_all
  · simp at h

theorem lastW_exists {u q : Nat} {o1 o2 : Op} (h1 : TUse t o1 u q) (hw : mw o1 u = true)
    (hlt : tkey t o1 < tkey t o2) : ∃ w, LastW t mw u q w o2 ∧ tkey t o1 ≤ tkey t w := by
  obtain ⟨m, _, ⟨hmU, hmW, hmLt⟩, hmax⟩ :=
    exists_max (tkey t) (fun w => TUse t w u q ∧ mw w u = true ∧ tkey t w < tkey t o2) t.ops ⟨o1, h1.1, h1, hw, hlt⟩
  exact ⟨m, ⟨hmU, hmW, hmLt, fun o' h' hu' hw' hl' => hmax o' h' ⟨hu', hw', hl'⟩⟩, hmax o1 h1.1 ⟨h1, hw, hlt⟩⟩

theorem trackedE_of {e1 e2 : Nat} {o : Op} {u q : Nat} (hne : e1 ≠ e2) (ho : TUse t o u q) (he : o.enc = e2)
    (h : (∃ w ∈ t.ops, LastW t mw u q w o ∧ w.enc = e1) ∨
      (mw o u = true ∧ ∃ r ∈ t.ops, TUse t r u q ∧ mw r u = false ∧ tkey t r < tkey t o ∧
        r.enc = e1 ∧ ∀ o' ∈ t.ops, TUse t o' u q → mw o' u = true → tkey t o' < tkey t o → tkey t o' < tkey t r)) :
    TrackedE t mw e1 e2 := ⟨hne, o, ho.1, he, u, mem_bufs_of_useQ t ho.2, q, ho.2, h⟩

theorem star_tracked_of {e1 e2 : Nat} (h : e1 ≠ e2 → TrackedE t mw e1 e2) : Star (TrackedE t mw) e1 e2 :=
  (Classical.em (e1 = e2)).elim (· ▸ Star.refl _) (Star.single ∘ h)

theorem tracked_closure (hn : DistinctN t) {u q : Nat} :
    ∀ (k : Nat) (o1 o2 : Op), tkey t o2 < k → TPair t mw u q o1 o2 → Star (TrackedE t mw) o1.enc o2.enc := by
  intro k; induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro o1 o2 hk ⟨h1, h2, _, hlt, hw⟩
    have via_w : ∀ w, LastW t mw u q w o2 → Star (TrackedE t mw) o1.enc w.enc → Star (TrackedE t mw) o1.enc o2.enc :=
      fun w hW hs => Star.trans hs (star_tracked_of t mw fun hne => trackedE_of t mw hne h2 rfl (.inl ⟨w, hW.1.1, hW, rfl⟩))
    have to_w : ∀ w, TUse t w u q → mw w u = true → tkey t o1 ≤ tkey t w → tkey t w < tkey t o2 →
        Star (TrackedE t mw) o1.enc w.enc := fun w hU hW hle hwo => by
      rcases Nat.lt_or_eq_of_le hle with hlt' | heq
      · exact (Classical.em (o1.enc = w.enc)).elim (· ▸ Star.refl _) fun he => ih o1 w (by omega) ⟨h1, hU, he, hlt', .inr hW⟩
      · rw [tkey_inj t hn h1.1 hU.1 heq]; exact Star.refl _
    rcases Bool.eq_false_or_eq_true (mw o1 u) with hw1 | hw1
    · obtain ⟨w, hW, hle⟩ := lastW_exists t mw h1 hw1 hlt; exact via_w w hW (to_w w hW.1 hW.2.1 hle hW.2.2.1)
    · have hw2 : mw o2 u = true := by grind
      by_cases hex : ∃ w, TUse t w u q ∧ mw w u = true ∧ tkey t o1 < tkey t w ∧ tkey t w < tkey t o2
      · obtain ⟨w', hU', hW', _, hw2'⟩ := hex; obtain ⟨w, hW, _⟩ := lastW_exists t mw hU' hW' hw2'
        exact via_w w hW (to_w w hW.1 hW.2.1 (by omega) hW.2.2.1)
      · refine star_tracked_of t mw fun hne =>
          trackedE_of t mw hne h2 rfl (.inr ⟨hw2, o1, h1.1, h1, hw1, hlt, rfl, fun o' ho' hU hW hl => ?_⟩)
        rcases Nat.lt_trichotomy (tkey t o') (tkey t o1) with h | h | h
        · exact h
        · rw [tkey_inj t hn ho' h1.1 h, hw1] at hW; cases hW
        · exact absurd ⟨o', hU, hW, h, hl⟩ hex

end Tracked

/-! ## Completeness of the checker -/

section Complete
variable (t : Trace) (mw mwR : Op → Nat → Bool) (tm : Nat → List Nat)

theorem enc_mem_keys {e : Nat} {i : EncInfo} (h : i ∈ (t.enc e).toList) : e ∈ t.encs.map Prod.fst :=
  List.mem_map.mpr ⟨(e, i), lookup_mem t.encs e i (Option.mem_toList.mp h), rfl⟩

theorem mem_vals {ev v : Nat} (h : v ∈ vals t ev) :
    (∃ g ∈ t.signals, g.ev = ev ∧ g.v = v) ∨ (∃ h ∈ t.hostSig, h.ev = ev ∧ h.v = v) ∨
    (∃ g ∈ t.qSignals, g.ev = ev ∧ g.v = v) := by
  simp only [vals, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at h; grind

theorem enc_mem_nodes {e : Nat} (h : e ∈ t.encs.map Prod.fst ∨ (∃ u ∈ t.fenceUpd, u.enc = e) ∨
    (∃ w ∈ t.fenceWait, w.enc = e) ∨ (∃ o ∈ t.ops, o.enc = e) ∨ ∃ m ∈ t.mlx, m.enc = e) :
    Node.enc e ∈ nodes t := by simp only [nodes, List.mem_append, List.mem_map, Node.enc.injEq] at h ⊢; grind

theorem ev_mem_nodes {ev v : Nat}
    (h : (∃ g ∈ t.signals, g.ev = ev ∧ g.v = v) ∨ (∃ h ∈ t.hostSig, h.ev = ev ∧ h.v = v) ∨
      (∃ g ∈ t.qSignals, g.ev = ev ∧ g.v = v)) : Node.ev ev v ∈ nodes t := by
  simp only [nodes, List.mem_append, List.mem_map, Node.ev.injEq]; grind

theorem step_mem_nodes {s : Nat} (h : s ∈ stepTimes t) : Node.step s ∈ nodes t := by
  simp only [nodes, List.mem_append, List.mem_map]; exact .inr ⟨s, h, rfl⟩

theorem commit_mem_steps {c : Nat} {ci : CBInfo} {s : Nat} (hc : ci ∈ (t.cb c).toList)
    (hs : ci.commit = some s) : s ∈ stepTimes t := by
  have hmem := lookup_mem t.cbs c ci (Option.mem_toList.mp hc)
  simp only [stepTimes, List.mem_append, List.mem_filterMap]; exact .inl (.inl ⟨(c, ci), hmem, hs⟩)

theorem target_mem {bv : Bool} : ∀ {x y : Node}, GE t mw bv x y → y ∈ nodes t
  | .enc _, .enc _, h => by
    rcases h with ⟨_, _, _, _, w, hw, _, _, _, rfl, _⟩ | ⟨_, o, ho, rfl, _⟩ |
      ⟨_, _, _, m2, hm2, _, _, _, _, rfl, _⟩ <;> exact enc_mem_nodes t (by grind)
  | .enc _, .ev _ _, h => by
    rcases h with ⟨g, hg, rfl, rfl, _⟩ | ⟨g, hg, rfl, rfl, _⟩ <;> exact ev_mem_nodes t (by grind)
  | .ev _ _, .ev _ _, h => ev_mem_nodes t (mem_vals t (by obtain ⟨_, rfl, _, _, hv⟩ := h; exact hv))
  | .ev _ _, .enc _, h => by
    rcases h with ⟨_, _, _, _, i, hi, _⟩ | ⟨_, _, _, _, _, i, hi, _⟩ <;> exact enc_mem_nodes t (.inl (enc_mem_keys t hi))
  | .step _, .enc _, ⟨_, hi, _⟩ => enc_mem_nodes t (.inl (enc_mem_keys t hi))
  | .step _, .ev _ _, h => by
    rcases h with ⟨g, hg, rfl, rfl, _⟩ | ⟨g, hg, _, rfl, rfl⟩ | ⟨g, hg, _, rfl, rfl⟩ <;> exact ev_mem_nodes t (by grind)
  | x, .step _, h => by cases x <;> exact h.elim

theorem source_mem {bv : Bool} : ∀ {x y : Node}, GE t mw bv x y → x ∈ nodes t
  | .enc _, .enc _, h => by
    rcases h with ⟨_, _, u, hu, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, ⟨w, hw, _, rfl⟩ |
      ⟨_, r, hr, _, _, _, rfl, _⟩⟩ | ⟨_, m1, hm1, _, _, _, _, _, rfl, _⟩ <;> exact enc_mem_nodes t (by grind)
  | .enc _, .ev _ _, h => by
    rcases h with ⟨_, _, _, _, i, hi, _⟩ | ⟨_, _, _, _, _, i, hi, _⟩ <;> exact enc_mem_nodes t (.inl (enc_mem_keys t hi))
  | .ev _ _, .ev _ _, h => ev_mem_nodes t (mem_vals t (by obtain ⟨_, rfl, _, hv, _⟩ := h; exact hv))
  | .ev _ _, .enc _, h => by
    rcases h with ⟨_, _, rfl, hl, _⟩ | ⟨_, _, rfl, hl, _⟩ <;> exact ev_mem_nodes t (mem_vals t (least_spec _ _ _ hl).1)
  | .step _, .enc _, ⟨_, _, _, hc, hs⟩ => step_mem_nodes t (commit_mem_steps t hc hs)
  | .step _, .ev _ _, h => by
    rcases h with ⟨_, _, _, _, _, hc, hs⟩ | ⟨g, hg, rfl, _, _⟩ | ⟨g, hg, rfl, _, _⟩
    · exact step_mem_nodes t (commit_mem_steps t hc hs)
    all_goals exact step_mem_nodes t (by simp only [stepTimes, List.mem_append, List.mem_map]; grind)
  | x, .step _, h => by cases x <;> exact h.elim

theorem ge_mono (bv : Bool) : ∀ x y, GE t mw false x y → GE t mw bv x y
  | .enc _, .enc _, h =>
    h.imp id (·.imp id fun ⟨hne, m1, h1, m2, h2, hu, hw, hf, he1, he2, hr⟩ =>
      ⟨hne, m1, h1, m2, h2, hu, hw, hf, he1, he2, fun v hv w hw' => by
        rcases hr v hv w hw' with ⟨h, _⟩ | ⟨_, h⟩
        · cases h
        · cases bv
          · exact .inr ⟨rfl, h⟩
          · exact .inl ⟨rfl, (least_spec _ _ _ h).2.1⟩⟩)
  | .ev _ _, .ev _ _, h => absurd h.1 (by decide)
  | .enc _, .ev _ _, h | .ev _ _, .enc _, h | .step _, .enc _, h | .step _, .ev _ _, h => h
  | x, .step _, h => by cases x <;> exact h.elim

theorem sigEnc_mem_vals {e ev v : Nat} (h : SigEnc t e ev v) : v ∈ vals t ev := by
  simp only [SigEnc, vals, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at h ⊢; grind

theorem stepEv_mem_vals {s ev v : Nat} (h : StepEv t s ev v) : v ∈ vals t ev := by
  simp only [StepEv, vals, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at h ⊢; grind

theorem ev_to_wait (bv : Bool) {ev v e : Nat} (hv : v ∈ vals t ev) (hw : WaitEnc t bv ev v e) :
    Star (GE t mw bv) (.ev ev v) (.enc e) := by
  have go : ∀ {wv : Nat}, Releases bv (vals t ev) v wv →
      (∀ m, least (vals t ev) wv = some m → GE t mw bv (.ev ev m) (.enc e)) → Star (GE t mw bv) (.ev ev v) (.enc e) :=
    fun hr hstep => by
      rcases hr with ⟨rfl, hle⟩ | ⟨rfl, hl⟩
      · obtain ⟨m, hm⟩ := least_exists _ _ _ hv hle; obtain ⟨hm1, _, hm3⟩ := least_spec _ _ _ hm
        exact (Nat.lt_or_eq_of_le (hm3 v hv hle)).elim
          (fun hlt => Star.tail (Star.single (show GE t mw true (.ev ev v) (.ev ev m) from ⟨rfl, rfl, hlt, hv, hm1⟩)) (hstep m hm))
          (fun heq => heq ▸ Star.single (hstep m hm))
      · exact Star.single (hstep v hl)
  exact hw.elim (fun ⟨w, hw, hev, hr, ha⟩ => go hr fun m hm => .inl ⟨w, hw, hev, hm, ha⟩)
    (fun ⟨w, hw, hev, hr, ha⟩ => go hr fun m hm => .inr ⟨w, hw, hev, hm, ha⟩)

theorem star_enc {r : Nat → Nat → Prop} {bv : Bool}
    (hr : ∀ a b, r a b → GE t mw bv (.enc a) (.enc b)) {e1 e2 : Nat} (h : Star r e1 e2) :
    Star (GE t mw bv) (.enc e1) (.enc e2) := by
  induction h with | refl => exact Star.refl _ | tail _ hs ih => exact Star.tail ih (hr _ _ hs)

theorem gpu_star (hn : DistinctN t) (hmw : ∀ o u, mwR o u = true → mw o u = true) (bv : Bool)
    {e1 e2 : Nat} (h : SpecGpu t mwR bv e1 e2) : Star (GE t mw bv) (.enc e1) (.enc e2) := by
  rcases h with h | ⟨ev, v, hsig, hwait⟩ | h | ⟨u, q, o1, o2, ⟨h1, h2, hne, hlt, hw⟩, rfl, rfl⟩
  · exact Star.single (.inl h)
  · exact Star.trans (Star.single (show GE t mw bv (.enc e1) (.ev ev v) from hsig))
      (ev_to_wait t mw bv (sigEnc_mem_vals t hsig) hwait)
  · exact Star.single (.inr (.inr h))
  · exact star_enc t mw (fun _ _ h => .inr (.inl h))
      (tracked_closure t mw hn (tkey t o2 + 1) o1 o2 (Nat.lt_succ_self _)
        ⟨h1, h2, hne, hlt, hw.imp (hmw _ _) (hmw _ _)⟩)

theorem step_star (bv : Bool) {s e : Nat} (h : StepTo t bv s e) : Star (GE t mw bv) (.step s) (.enc e) :=
  h.elim (fun h => Star.single h) fun ⟨ev, v, hsev, hwait⟩ =>
    Star.trans (Star.single (show GE t mw bv (.step s) (.ev ev v) from hsev))
      (ev_to_wait t mw bv (stepEv_mem_vals t hsev) hwait)

theorem chain_inv (hn : DistinctN t) (hmw : ∀ o u, mwR o u = true → mw o u = true)
    (hc : Causal t mw tm) {e1 e2 : Nat} (hp : Plus (SpecE t mwR tm false) e1 e2) :
    Star (GE t mw false) (.enc e1) (.enc e2) ∨
    ∃ x, ∃ ix ∈ (t.enc x).toList, ∃ h ∈ tm ix.cb, ∃ s ∈ stepTimes t, h < s ∧
      Star (GE t mw false) (.enc e1) (.enc x) ∧ Star (GE t mw false) (.step s) (.enc e2) := by
  have mkHost : ∀ {x y : Nat}, HostE t tm false x y → Star (GE t mw false) (.enc e1) (.enc x) →
      ∃ z, ∃ iz ∈ (t.enc z).toList, ∃ h ∈ tm iz.cb, ∃ s ∈ stepTimes t, h < s ∧
        Star (GE t mw false) (.enc e1) (.enc z) ∧ Star (GE t mw false) (.step s) (.enc y) :=
    fun ⟨i1, hi1, h, hh, s, hs, hlt, hst⟩ hx => ⟨_, i1, hi1, h, hh, s, hs, hlt, hx, step_star t mw false hst⟩
  induction hp with
  | single hs => cases hs with
    | gpu hg => exact .inl (gpu_star t mw mwR hn hmw false hg)
    | host hh => exact .inr (mkHost hh (Star.refl _))
  | tail _ hs ih =>
    rcases ih with ih | ⟨x, ix, hix, h, hh, s, hs', hlt, hx, hy⟩
    · cases hs with
      | gpu hg => exact .inl (Star.trans ih (gpu_star t mw mwR hn hmw false hg))
      | host hh => exact .inr (mkHost hh ih)
    · cases hs with
      | gpu hg => exact .inr ⟨x, ix, hix, h, hh, s, hs', hlt, hx, Star.trans hy (gpu_star t mw mwR hn hmw false hg)⟩
      | host hh2 =>
        obtain ⟨i2, hi2, h2, hh2, s2, hs2, hlt2, hst2⟩ := hh2
        have := hc s _ hy i2 hi2 h2 hh2
        exact .inr ⟨x, ix, hix, h, hh, s2, hs2, by omega, hx, step_star t mw false hst2⟩

theorem reach_found (hwf : OpWf t) (hn : DistinctN t)
    (hmw : ∀ o u, mwR o u = true → mw o u = true) (hc : Causal t mw tm) {a b : Op}
    (hb : b ∈ t.ops) (hne : a.enc ≠ b.enc) (hp : Plus (SpecE t mwR tm false) a.enc b.enc)
    (bv : Bool) : ReachR t mw (Star (GE t mw bv)) bv tm a b := by
  rcases chain_inv t mw mwR tm hn hmw hc hp with h | ⟨x, ix, hix, h, hh, s, hs, hlt, hax, hsb⟩
  · exact (Star.head_cases h).elim (fun he => absurd (Node.enc.inj he) hne)
      fun ⟨z, hz, hzb⟩ => .inl ⟨z, target_mem t mw hz, ge_mono t mw bv _ _ hz, Star.mono (ge_mono t mw bv) hzb⟩
  · refine .inr ⟨x, enc_mem_keys t hix, Star.mono (ge_mono t mw bv) hax, ix, hix, ?_, h, hh,
      .inr ⟨s, hs, hlt, Star.mono (ge_mono t mw bv) hsb⟩⟩
    intro hcb; obtain ⟨ib, hib, hibcb⟩ := hwf b hb
    have := hc s b.enc hsb ib hib h (by rw [hibcb, ← hcb]; exact hh); omega

theorem may_found (hwf : OpWf t) (hn : DistinctN t)
    (hmw : ∀ o u, mwR o u = true → mw o u = true) (hc : Causal t mw tm) {a b : Op}
    (hb : b ∈ t.ops) (hcb : CommittedAfter t b) (hp : Plus (SpecE t mwR tm false) b.enc a.enc) :
    MayReachR t (Star (GE t mw false)) b a := by
  obtain ⟨ib, hib, hibcb⟩ := hwf b hb
  rcases chain_inv t mw mwR tm hn hmw hc hp with h | ⟨x, ix, hix, h, hh, s, hs, hlt, hbx, hsa⟩
  · exact .inl ⟨ib, hib, (b.enc, ib), lookup_mem t.encs b.enc ib (Option.mem_toList.mp hib), Nat.le_refl _, h⟩
  · obtain ⟨c, hc', k, hk, hbk⟩ := hcb
    have hstep : GE t mw false (.step k) (.enc b.enc) := ⟨ib, hib, c, by rw [hibcb]; exact hc', Option.mem_toList.mp hk⟩
    have := hc k x (Star.trans (Star.single hstep) hbx) ix hix h hh
    exact .inr ⟨s, hs, by omega, hsa⟩

/-! ## Metal 4 stage-exact intra-encoder barrier chain lemmas -/

private def bitSub (a b : Nat) : Prop := ∀ k, a.testBit k = true → b.testBit k = true
private theorem bitSub_or_left (a b : Nat) : bitSub a (a ||| b) := fun _ hk => by simp [Nat.testBit_or, hk]
private theorem bitSub_or_right (a b : Nat) : bitSub b (a ||| b) := fun _ hk => by simp [Nat.testBit_or, hk]
private theorem bitSub_or_mono {a1 a2 b1 b2 : Nat} (h1 : bitSub a1 a2) (h2 : bitSub b1 b2) :
    bitSub (a1 ||| b1) (a2 ||| b2) := fun k hk => by simp only [Nat.testBit_or, Bool.or_eq_true] at hk ⊢; exact hk.imp (h1 k) (h2 k)
private theorem testBit_one_shiftLeft (k j : Nat) : (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem and_ne_zero_iff (a b : Nat) : (a &&& b) ≠ 0 ↔ ∃ k, a.testBit k = true ∧ b.testBit k = true := by
  constructor
  · intro h; refine Classical.byContradiction fun hnone => h (Nat.eq_of_testBit_eq fun k => ?_)
    rw [Nat.testBit_and, Nat.zero_testBit]; cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
  · rintro ⟨k, ha, hb⟩ heq; have := congrArg (·.testBit k) heq; simp [Nat.testBit_and, ha, hb] at this

private theorem and_ne_zero_mono {a1 a2 b : Nat} (hsub : bitSub a1 a2) (h : (a1 &&& b) ≠ 0) : (a2 &&& b) ≠ 0 :=
  let ⟨k, h1, h2⟩ := (and_ne_zero_iff a1 b).mp h; (and_ne_zero_iff a2 b).mpr ⟨k, hsub k h1, h2⟩

private theorem m4StageStep_ge (init r : Nat) (br : Barrier) : bitSub r (m4StageStep init r br) := by
  unfold m4StageStep; split; · exact bitSub_or_left _ _
  · exact fun _ h => h

private theorem m4StageStep_mono {init1 init2 r1 r2 : Nat} (hi : bitSub init1 (init2 ||| r2))
    (hr : bitSub r1 r2) (br : Barrier) : bitSub (m4StageStep init1 r1 br) (m4StageStep init2 r2 br) := by
  unfold m4StageStep; split
  · rename_i h1
    have hsub : bitSub (init1 ||| r1) (init2 ||| r2) := fun k hk => by
      simp only [Nat.testBit_or, Bool.or_eq_true] at hk; exact hk.elim (hi k) (bitSub_or_right init2 r2 k ∘ hr k)
    rw [ite_eq_left (by simpa [bne_iff_ne] using and_ne_zero_mono hsub (by simpa [bne_iff_ne] using h1))]
    exact bitSub_or_mono hr fun _ h => h
  · exact fun k hk => m4StageStep_ge init2 r2 br k (hr k hk)

private theorem foldl_m4StageStep_ge (init : Nat) : ∀ (l : List Barrier) (r : Nat), bitSub r (l.foldl (m4StageStep init) r)
  | [], _ => fun _ h => h
  | br :: l, r => fun k hk => foldl_m4StageStep_ge init l _ k (m4StageStep_ge init r br k hk)

private theorem foldl_m4StageStep_mono {init1 init2 : Nat} :
    ∀ (l : List Barrier) {r1 r2 : Nat}, bitSub init1 (init2 ||| r2) → bitSub r1 r2 →
      bitSub (l.foldl (m4StageStep init1) r1) (l.foldl (m4StageStep init2) r2)
  | [], _, _, _, hr => hr
  | br :: l, _, _, hi, hr =>
    foldl_m4StageStep_mono l (fun k hk => bitSub_or_mono (fun _ h => h) (m4StageStep_ge init2 _ br) k (hi k hk)) (m4StageStep_mono hi hr br)

private theorem foldl_m4StageStep_sublist (init : Nat) : ∀ {l1 l2 : List Barrier} {r : Nat},
    l1.Sublist l2 → bitSub (l1.foldl (m4StageStep init) r) (l2.foldl (m4StageStep init) r)
  | _, _, _, .slnil => fun _ h => h
  | _, _, r, .cons br h => fun k hk =>
    foldl_m4StageStep_mono _ (bitSub_or_left init _) (m4StageStep_ge init r br) k (foldl_m4StageStep_sublist init h k hk)
  | _, _, _, .cons_cons _ h => by simp only [List.foldl_cons]; exact foldl_m4StageStep_sublist init h

private theorem sortBars_pairwise (l : List Barrier) : (sortBars l).Pairwise (fun a b => a.n ≤ b.n) := by
  simpa [sortBars] using List.pairwise_mergeSort (le := fun a b : Barrier => decide (a.n ≤ b.n))
    (by intro _ _ _ h1 h2; simp at *; omega) (by intro _ _; simp; omega) l

private theorem filter_sublist_imp {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).Sublist (l.filter q)
  | [] => .slnil
  | x :: l => by
    simp only [List.filter_cons]
    cases hp : p x with
    | false => cases q x with | false => exact filter_sublist_imp h l | true => exact .cons x (filter_sublist_imp h l)
    | true => rw [h x hp]; exact .cons_cons x (filter_sublist_imp h l)

private theorem filter_split_lt {l : List Barrier} (hp : l.Pairwise (fun a b => a.n ≤ b.n))
    {lo mid hi : Nat} (h1 : lo < mid) (h2 : mid < hi) :
    ∃ l1 l2, l.filter (fun br => decide (lo < br.n) && decide (br.n < hi)) = l1 ++ l2 ∧
      (l.filter (fun br => decide (lo < br.n) && decide (br.n < mid))).Sublist l1 ∧
      (l.filter (fun br => decide (mid < br.n) && decide (br.n < hi))).Sublist l2 := by
  let p1 (br : Barrier) := decide (lo < br.n) && decide (br.n < mid)
  let p2 (br : Barrier) := decide (mid ≤ br.n) && decide (br.n < hi)
  refine ⟨l.filter p1, l.filter p2, ?_, List.Sublist.refl _,
    filter_sublist_imp (fun br h => by simp only [p2, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega) l⟩
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hp' := List.pairwise_cons.mp hp; have heq := ih hp'.2; simp only [List.filter_cons]
    by_cases hxm : x.n < mid
    · rw [show p2 x = false by simp [p2]; omega]
      by_cases hlo : lo < x.n <;> simp [p1, hlo, hxm, show x.n < hi by omega, heq]
    · have hnil : l.filter p1 = [] := List.filter_eq_nil_iff.mpr fun y hy => by have := hp'.1 y hy; simp [p1]; omega
      rw [hnil] at heq; rw [show p1 x = false by simp [p1]; omega, hnil]
      by_cases hhi : x.n < hi <;> simp [p2, hhi, show mid ≤ x.n by omega, show lo < x.n by omega, heq]

theorem m4BarrierBetween_single {a b : Op} {br : Barrier} (_he : a.enc = b.enc)
    (hbr : br ∈ t.barriers) (hbe : br.enc = a.enc) (h1 : a.n < br.n) (h2 : br.n < b.n)
    (hm4 : br.m4 = true) (hvis : br.visOk = true)
    (ha : (br.after &&& a.stage) != 0) (hb : (br.before &&& b.stage) != 0) : M4BarrierBetween t a b := by
  have hmem : br ∈ (m4BarsEnc t a.enc).filter fun x => decide (a.n < x.n) && decide (x.n < b.n) :=
    List.mem_filter.mpr ⟨List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨hbr, by simp [hbe, hm4, hvis]⟩), by simp [h1, h2]⟩
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hmem
  unfold M4BarrierBetween m4ReachStages; rw [hsplit, List.foldl_append, List.foldl_cons]
  have hfire : ((a.stage ||| l1.foldl (m4StageStep a.stage) 0) &&& br.after) ≠ 0 :=
    and_ne_zero_mono (bitSub_or_left _ _) (by rw [Nat.and_comm]; simpa [bne_iff_ne] using ha)
  have hstep : bitSub br.before (m4StageStep a.stage (l1.foldl (m4StageStep a.stage) 0) br) := by
    let r0 := l1.foldl (m4StageStep a.stage) 0
    show bitSub br.before (if (((a.stage ||| r0) &&& br.after) != 0) = true then r0 ||| br.before else r0)
    rw [ite_eq_left (by simpa [bne_iff_ne] using hfire)]; exact bitSub_or_right _ _
  exact by simpa [bne_iff_ne] using and_ne_zero_mono (fun k hk => foldl_m4StageStep_ge a.stage l2 _ k (hstep k hk)) (by simpa [bne_iff_ne] using hb)

theorem m4BarrierBetween_trans {a c b : Op} (he1 : a.enc = c.enc) (_he2 : c.enc = b.enc)
    (hl1 : a.n < c.n) (hl2 : c.n < b.n) (hcs : ∃ k, c.stage = 1 <<< k)
    (h1 : M4BarrierBetween t a c) (h2 : M4BarrierBetween t c b) : M4BarrierBetween t a b := by
  obtain ⟨l1, l2, hsplit, hs1, hs2⟩ :=
    filter_split_lt (sortBars_pairwise (t.barriers.filter fun br => br.enc == a.enc && br.m4 && br.visOk)) hl1 hl2
  have h1' : bitSub c.stage (l1.foldl (m4StageStep a.stage) 0) := by
    obtain ⟨k, hk⟩ := hcs
    obtain ⟨j, hj1, hj2⟩ := (and_ne_zero_iff (m4ReachStages t a.enc a.n c.n a.stage) (1 <<< k)).mp
      (by rw [← hk]; simpa [M4BarrierBetween, bne_iff_ne] using h1)
    rw [testBit_one_shiftLeft] at hj2; have hkj : k = j := by simpa using hj2
    intro m hm; rw [hk, testBit_one_shiftLeft] at hm; have hkm : k = m := by simpa using hm
    exact foldl_m4StageStep_sublist a.stage (r := 0) hs1 m (by rw [← hkm, hkj]; exact hj1)
  have hreach2 : bitSub (m4ReachStages t a.enc c.n b.n c.stage)
      (l2.foldl (m4StageStep a.stage) (l1.foldl (m4StageStep a.stage) 0)) := fun k hk =>
    foldl_m4StageStep_mono l2 (fun m hm => bitSub_or_right _ _ m (h1' m hm)) (fun _ h => by simp at h) k
      (foldl_m4StageStep_sublist c.stage (r := 0) hs2 k hk)
  unfold M4BarrierBetween m4ReachStages m4BarsEnc; rw [hsplit, List.foldl_append]
  exact by simpa [bne_iff_ne] using and_ne_zero_mono hreach2 (by rw [he1]; simpa [M4BarrierBetween, bne_iff_ne] using h2)

theorem intra_complete {u : Nat} {a b : Op} (h : Plus (IntraE t u) a b) :
    a.enc = b.enc ∧ a.n < b.n ∧ IntraOrdered t a b u := by
  let P (x y : Op) : Prop := ∀ i ∈ (t.enc x.enc).toList, i.compute = false ∨
    (i.concurrent = false ∧ ¬ InCall t x y) ∨ BarrierBetween t x y u ∨
    (M4BarrierBetween t x y ∧ (∃ k, y.stage = 1 <<< k))
  have key : ∀ {x y}, IntraE t u x y → x.enc = y.enc ∧ x.n < y.n ∧ P x y := fun hab => by
    cases hab with
    | blit he hi hc hlt => exact ⟨he, hlt, fun _ hi' => by rw [hi] at hi'; simp at hi'; subst hi'; exact .inl hc⟩
    | serial he hi hc hlt hcall => exact ⟨he, hlt, fun _ hi' => by rw [hi] at hi'; simp at hi'; subst hi'; exact .inr (.inl ⟨hc, hcall⟩)⟩
    | barrier he hbr hbe h1 h2 hm4 hcov => exact ⟨he, Nat.lt_trans h1 h2, fun _ _ => .inr (.inr (.inl ⟨_, hbr, hbe, h1, h2, hm4, hcov⟩))⟩
    | m4barrier he hbr hbe h1 h2 hm4 hvis ha hb _ hbs =>
      exact ⟨he, Nat.lt_trans h1 h2, fun _ _ => .inr (.inr (.inr ⟨m4BarrierBetween_single t he hbr hbe h1 h2 hm4 hvis ha hb, hbs⟩))⟩
  have hstrong : a.enc = b.enc ∧ a.n < b.n ∧ P a b := by
    induction h with
    | single hab => exact key hab
    | @tail c b' _ hcb ih =>
      obtain ⟨he1, hl1, ho1⟩ := ih; obtain ⟨he2, hl2, ho2⟩ := key hcb
      refine ⟨he1.trans he2, Nat.lt_trans hl1 hl2, fun i hi => ?_⟩
      rcases ho1 i hi with h | ⟨hc1, hn1⟩ | ⟨br, hbr, hbe, h1, h2, hm4, hcov⟩ | ⟨hm1, hcs⟩
      · exact .inl h
      · exact .inr (.inl ⟨hc1, fun ⟨cl, hm, hce, hlo, hhi⟩ => hn1 ⟨cl, hm, hce, hlo, by omega⟩⟩)
      · exact .inr (.inr (.inl ⟨br, hbr, hbe, h1, Nat.lt_trans h2 hl2, hm4, hcov⟩))
      · rcases ho2 i (he1 ▸ hi) with h | ⟨hc2, hn2⟩ | ⟨br, hbr, hbe, h1, h2, hm4, hcov⟩ | ⟨hm2, hbs⟩
        · exact .inl h
        · exact .inr (.inl ⟨hc2, fun ⟨cl, hm, hce, hlo, hhi⟩ => hn2 ⟨cl, hm, hce.trans he1, by omega, hhi⟩⟩)
        · exact .inr (.inr (.inl ⟨br, hbr, hbe.trans he1.symm, Nat.lt_trans hl1 h1, h2, hm4, hcov⟩))
        · exact .inr (.inr (.inr ⟨m4BarrierBetween_trans t he1 he2 hl1 hl2 hcs hm1 hm2, hbs⟩))
  exact ⟨hstrong.1, hstrong.2.1, fun i hi => by have := hstrong.2.2 i hi; grind⟩

theorem op_chain {tm : Nat → List Nat} {bv : Bool} {u : Nat} {a b : Op}
    (h : Plus (OpE t mwR tm bv u) a b) : Plus (IntraE t u) a b ∨ Plus (SpecE t mwR tm bv) a.enc b.enc := by
  induction h with
  | single hs => cases hs with | intra hi => exact .inl (Plus.single hi) | cross _ hs => exact .inr hs
  | @tail c b' _ hcb ih => cases hcb with
    | intra hi => have hce := (intra_complete t (Plus.single hi)).1; exact ih.imp (Plus.tail · hi) (by rw [hce]; exact id)
    | cross _ hs => exact .inr (ih.elim (fun hl => (intra_complete t hl).1 ▸ hs) (Plus.trans · hs))

theorem checker_complete (hwf : OpWf t) (hn : DistinctN t) (hmw : ∀ o u, mwR o u = true → mw o u = true)
    (hc : Causal t mw tm) (hacyc : Acyclic t mwR tm) {u : Nat} {a b : Op} (hb : b ∈ t.ops)
    (h : Plus (OpE t mwR tm false u) a b) (bv : Bool) :
    (a.enc = b.enc ∧ IntraOrdered t a b u) ∨ (a.enc ≠ b.enc ∧ ReachR t mw (Star (GE t mw bv)) bv tm a b) :=
  (op_chain t mwR h).imp (fun hi => ⟨(intra_complete t hi).1, (intra_complete t hi).2.2⟩)
    fun hs => let hne : a.enc ≠ b.enc := fun he => hacyc _ (he ▸ hs)
      ⟨hne, reach_found t mw mwR tm hwf hn hmw hc hb hne hs bv⟩

theorem reverse_complete (hwf : OpWf t) (hn : DistinctN t) (hmw : ∀ o u, mwR o u = true → mw o u = true)
    (hc : Causal t mw tm) (hacyc : Acyclic t mwR tm) {u : Nat} {a b : Op} (ha : a ∈ t.ops) (hb : b ∈ t.ops)
    (hlt : a.n < b.n) (hcb : CommittedAfter t b) (h : Plus (OpE t mwR tm false u) b a) :
    MayReachR t (Star (GE t mw false)) b a ∧ ReachR t mw (Star (GE t mw false)) false tm b a :=
  (op_chain t mwR h).elim (fun hi => absurd (intra_complete t hi).2.1 (Nat.lt_asymm hlt))
    fun hs => let hne : b.enc ≠ a.enc := fun he => hacyc _ (he ▸ hs)
      ⟨may_found t mw mwR tm hwf hn hmw hc hb hcb hs, reach_found t mw mwR tm hwf hn hmw hc ha hne hs false⟩

end Complete

/-! ## The verdict -/

section Outcomes
variable (t : Trace) (mw mwR : Op → Nat → Bool)

theorem ordered_complete (hwf : OpWf t) (hn : DistinctN t) (hmw : ∀ o u, mwR o u = true → mw o u = true)
    (hc : Causal t mw (hostTimes t)) (hacyc : Acyclic t mwR (hostTimes t)) {u : Nat} {a b : Op}
    (ha : a ∈ t.ops) (hb : b ∈ t.ops) (hlt : a.n < b.n) (hcb : CommittedAfter t b)
    (h : Plus (OpE t mwR (hostTimes t) false u) a b ∨ Plus (OpE t mwR (hostTimes t) false u) b a) :
    verdict t mw a b u = .ordered := by
  unfold verdict verdictR; split
  · rfl
  · exfalso; apply ‹¬ _›
    exact h.imp (fun h => (checker_complete t mw mwR _ hwf hn hmw hc hacyc hb h true).imp id fun ⟨hne, h⟩ => ⟨hne, .inr (.inl h)⟩)
      (fun h => .inl (reverse_complete t mw mwR _ hwf hn hmw hc hacyc ha hb hlt hcb h))

theorem m4Direct_ordered {a b : Op} {u : Nat} (hc : hasM4Cross t = true) (hne : a.enc ≠ b.enc)
    (h : m4Direct t a b = true ∨ m4Direct t b a = true) : verdict t mw a b u = .ordered := by
  unfold verdict verdictR; split
  · rfl
  · exfalso; apply ‹¬ _›
    exact h.imp (fun h => .inr ⟨hne, .inr (.inr ⟨hc, hne, .inl h⟩)⟩) fun h => .inr ⟨hc, hne.symm, .inl h⟩

theorem definite_sound (hwf : OpWf t) (hn : DistinctN t) (hmw : ∀ o u, mwR o u = true → mw o u = true)
    (hc : Causal t mw (laxTimes t)) (hacyc : Acyclic t mwR (laxTimes t)) {u : Nat} {a b : Op}
    (ha : a ∈ t.ops) (hb : b ∈ t.ops) (hlt : a.n < b.n) (hcb : CommittedAfter t b)
    (hv : verdict t mw a b u = .unordered) :
    ¬ Plus (OpE t mwR (laxTimes t) false u) a b ∧ ¬ Plus (OpE t mwR (laxTimes t) false u) b a ∧
      ¬ M4Ord t mw (Star (GE t mw true)) true (laxTimes t) a b ∧
      ¬ M4Ord t mw (Star (GE t mw false)) false (laxTimes t) b a := by
  unfold verdict verdictR at hv
  split at hv; · cases hv
  rename_i h1; split at hv; · cases hv
  rename_i h2
  have noCross : ∀ {hne : a.enc ≠ b.enc}, (ReachR t mw (Star (GE t mw true)) true (laxTimes t) a b ∨
      M4Ord t mw (Star (GE t mw true)) true (laxTimes t) a b) → False := fun hr =>
    (Classical.em (Shortcut t a b u)).elim (fun hs => h1 (.inl (.inr ⟨‹_›, .inl hs⟩))) (fun hs => h2 (.inl ⟨‹_›, hs, hr⟩))
  exact ⟨fun h => (checker_complete t mw mwR _ hwf hn hmw hc hacyc hb h true).elim (h1 ∘ .inl ∘ .inl)
      (fun ⟨hne, h⟩ => noCross (hne := hne) (.inl h)),
    fun h => h2 (.inr (.inl (reverse_complete t mw mwR _ hwf hn hmw hc hacyc ha hb hlt hcb h))),
    fun hm => noCross (hne := hm.2.1) (.inr hm), fun hm => h2 (.inr (.inr hm))⟩

theorem texBarrier_scope_ordered {a b : Op} {u : Nat} {br : Barrier}
    (ht : t.isTex u = true) (he : a.enc = b.enc) (hbr : br ∈ t.barriers) (hbe : br.enc = a.enc)
    (h1 : a.n < br.n) (h2 : br.n < b.n) (hm4 : br.m4 = false) (hbt : br.textures = true) : IntraE t u a b :=
  IntraE.barrier he hbr hbe h1 h2 hm4 (.inl (by simp [Barrier.coversScope, ht, hbt]))

theorem texBarrier_bufferScope_insufficient {a b : Op} {u : Nat} {i : EncInfo}
    (ht : t.isTex u = true) (hi : t.enc a.enc = some i) (hcomp : i.compute = true) (hconc : i.concurrent = true)
    (hbars : ∀ br ∈ t.barriers, br.enc = a.enc → a.n < br.n → br.n < b.n →
      br.m4 = false ∧ br.textures = false ∧ u ∉ br.res) : ¬ IntraE t u a b := fun h => by
  cases h with
  | blit _ hi' hc _ => rw [hi] at hi'; cases hi'; simp [hcomp] at hc
  | serial _ hi' hc _ _ => rw [hi] at hi'; cases hi'; simp [hconc] at hc
  | barrier _ hbr hbe h1 h2 _ hcov =>
    obtain ⟨_, hbt, hnr⟩ := hbars _ hbr hbe h1 h2
    exact hcov.elim (fun hcs => by simp [Barrier.coversScope, ht, hbt] at hcs) hnr
  | m4barrier _ hbr hbe h1 h2 hm4 _ _ _ _ _ => obtain ⟨hm4f, _, _⟩ := hbars _ hbr hbe h1 h2; simp [hm4] at hm4f

end Outcomes

end AIRLean.CmdOrder
