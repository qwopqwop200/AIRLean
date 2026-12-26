import AIRLean.Model.Phases

/-! # Intra-SIMD-group communication across collectives (`PhaseRaceFree`, `epoch_det_sg`, `phased_det_sg`) -/

namespace AIRLean.SimdPhases
open AIRLean.Epoch AIRLean.Phases

set_option linter.unusedSectionVars false

universe u
variable {σ α V ι T C R G : Type u}

def ph (h : List (Ev V T C ι)) : Nat := (colls h).length

theorem ph_le {h h' : List (Ev V T C ι)} (hs : h <:+ h') : ph h ≤ ph h' :=
  (List.IsSuffix.filterMap _ hs).length_le

section Defs
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable (S0 : ι → σ) (m0 : α → V)

def WrAt (i : ι) (h : List (Ev V T C ι)) (a : α) (n : Nat) : Prop :=
  ∃ q e p s mi v nx, h = q ++ e :: p ∧ replay K i (S0 i, m0) p = some (s, mi) ∧
    K.step s = .wr a v nx ∧ ph p = n

def RdAt (i : ι) (h : List (Ev V T C ι)) (a : α) (n : Nat) : Prop :=
  ∃ q e p s mi k, h = q ++ e :: p ∧ replay K i (S0 i, m0) p = some (s, mi) ∧
    K.step s = .rd a k ∧ ph p = n

def PhaseRaceFree (H : ι → List (Ev V T C ι)) : Prop :=
  ∀ i ∈ K.ids, ∀ j ∈ K.ids, i ≠ j → ∀ a n n', WrAt K S0 m0 i (H i) a n →
    (RdAt K S0 m0 j (H j) a n' ∨ WrAt K S0 m0 j (H j) a n') → K.gid i = K.gid j ∧ n ≠ n'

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
    PhaseRaceFree K S0 m0 H := fun i hi j hj hij a _ _ ⟨q, e, p, s, mi, v, nx, h1, h2, h3, _⟩ hj' =>
  let ⟨hnr, hnw⟩ := h i hi j hj hij a ⟨q, e, p, s, mi, v, nx, h1, h2, h3⟩
  hj'.elim (fun ⟨q', e', p', s', mi', k, h1', h2', h3', _⟩ => absurd ⟨q', e', p', s', mi', k, h1', h2', h3'⟩ hnr)
    (fun ⟨q', e', p', s', mi', v', nx', h1', h2', h3', _⟩ => absurd ⟨q', e', p', s', mi', v', nx', h1', h2', h3'⟩ hnw)

theorem wrAt_le {i : ι} {h : List (Ev V T C ι)} {a : α} {n : Nat}
    (hw : WrAt K S0 m0 i h a n) : n ≤ ph h := by
  obtain ⟨q, e, p, _, _, _, _, rfl, _, _, rfl⟩ := hw
  exact ph_le ((List.suffix_cons e p).trans (List.suffix_append q _))

theorem wrAt_mono {i : ι} {h h' : List (Ev V T C ι)} {a : α} {n : Nat}
    (hw : WrAt K S0 m0 i h a n) (hs : h <:+ h') : WrAt K S0 m0 i h' a n := by
  obtain ⟨q, e, p, s, mi, v, nx, rfl, h2, h3, h4⟩ := hw; obtain ⟨r, rfl⟩ := hs
  exact ⟨r ++ q, e, p, s, mi, v, nx, by simp, h2, h3, h4⟩

theorem wrAt_cons {i : ι} {h : List (Ev V T C ι)} {e : Ev V T C ι} {s : σ} {mi : α → V}
    (hrep : replay K i (S0 i, m0) h = some (s, mi)) {a : α} {n : Nat}
    (hw : WrAt K S0 m0 i (e :: h) a n) :
    WrAt K S0 m0 i h a n ∨ ((∃ v nx, K.step s = .wr a v nx) ∧ n = ph h) := by
  obtain ⟨q, e', p, s', mi', v, nx, h1, h2, h3, h4⟩ := hw
  rcases cons_eq_append_cons h1 with ⟨_, _, rfl⟩ | ⟨q', _, h1'⟩
  · rw [hrep] at h2; cases h2; exact .inr ⟨⟨v, nx, h3⟩, h4.symm⟩
  · exact .inl ⟨q', e', p, s', mi', v, nx, h1', h2, h3, h4⟩

theorem ph_le_live {x : XCfg σ α V T C ι} (hG : GInv K x) {i k : ι} (hi : i ∈ K.ids)
    (hk : k ∈ K.ids) (hg : K.gid k = K.gid i) (hlive : K.step (x.S i) ≠ .halt) :
    ph (x.H k) ≤ ph (x.H i) := by
  obtain ⟨_, hL, _⟩ := hG (K.gid i)
  obtain ⟨_, hpi, hori, _⟩ := hL i hi rfl; obtain ⟨_, hpk, _, _⟩ := hL k hk hg
  obtain rfl := hori.resolve_right hlive
  have h := congrArg List.length (hpk.symm.trans hpi); simp only [List.length_append, List.nil_append] at h
  unfold ph; omega

theorem phase_closed {c x : XCfg σ α V T C ι} (hWc : Wf K S0 m0 c) (hWx : Wf K S0 m0 x)
    (hG : GInv K x) {i k : ι} (hi : i ∈ K.ids) (hk : k ∈ K.ids) (hg : K.gid k = K.gid i)
    (hlive : K.step (x.S i) ≠ .halt) (hsuf : x.H k <:+ c.H k)
    {q : List (Ev V T C ι)} {e : Ev V T C ι} {p : List (Ev V T C ι)}
    (hc : c.H k = q ++ e :: p) (hp : ph p < ph (x.H i)) : e :: p <:+ x.H k := by
  obtain ⟨⟨_, hrep⟩, _⟩ := hWx k hk
  by_cases hhalt : K.step (x.S k) = .halt
  · rw [← stopped_eq K hWc hk hsuf hrep (.inl hhalt), hc]; exact List.suffix_append q _
  · have heq := Nat.le_antisymm (ph_le_live K hG hi hk hg hlive) (ph_le_live K hG hk hi hg.symm hhalt)
    have hep : e :: p <:+ c.H k := hc ▸ List.suffix_append q _
    by_cases hlen : (x.H k).length ≤ p.length
    · have := ph_le (List.suffix_of_suffix_length_le hsuf ((List.suffix_cons e p).trans hep) hlen); omega
    · exact List.suffix_of_suffix_length_le hep hsuf (by simp; omega)

theorem view_extend {i : ι} {h : List (Ev V T C ι)} {s1 : σ} {m1 : α → V}
    (h1 : replay K i (S0 i, m0) h = some (s1, m1)) {a : α} :
    ∀ {q : List (Ev V T C ι)} {s2 : σ} {m2 : α → V},
      replay K i (S0 i, m0) (q ++ h) = some (s2, m2) → m2 a ≠ m1 a →
      ∃ n, WrAt K S0 m0 i (q ++ h) a n ∧ ph h ≤ n
  | [], _, _, h2, hne => by rw [List.nil_append, h1] at h2; cases h2; exact absurd rfl hne
  | e :: q, _, m2, h2, hne => by
    rw [List.cons_append, replay_cons] at h2
    cases hq : replay K i (S0 i, m0) (q ++ h) with
    | none => rw [hq] at h2; cases h2
    | some y =>
      obtain ⟨s', m'⟩ := y; rw [hq] at h2
      by_cases hm : m' a = m1 a
      · simp only [Option.bind_some] at h2
        cases hst : K.step s' with
        | wr b v nx =>
          obtain ⟨rfl, hy⟩ := rstep_wr K hst h2; have hm2 : m2 = upd m' b v := (Prod.mk.inj hy).2; subst hm2
          by_cases hba : b = a
          · subst hba; exact ⟨ph (q ++ h), ⟨[], .wr, q ++ h, s', m', v, nx, rfl, hq, hst, rfl⟩, ph_le (List.suffix_append q h)⟩
          · simp [upd_other _ _ (Ne.symm hba)] at hne; exact absurd hm hne
        | rd _ _ => obtain ⟨_, _, hy⟩ := rstep_rd K hst h2; cases hy; exact absurd hm hne
        | coll _ _ _ => obtain ⟨_, _, hy⟩ := rstep_coll K hst h2; cases hy; exact absurd hm hne
        | bar t n => simp [rstep_stopped K (.inr ⟨t, n, hst⟩)] at h2
        | halt => simp [rstep_stopped K (.inl hst)] at h2
      · obtain ⟨n, hw, hn⟩ := view_extend h1 hq hm; exact ⟨n, wrAt_mono K hw (List.suffix_cons e _), hn⟩

theorem exists_max (P : Nat → Prop) :
    ∀ B, (∃ n, P n) → (∀ n, P n → n ≤ B) → ∃ n, P n ∧ ∀ m, P m → m ≤ n
  | 0, ⟨n, hn⟩, hb => ⟨n, hn, fun m hm => by have := hb m hm; have := hb n hn; omega⟩
  | B + 1, hex, hb => by
      by_cases h : P (B + 1)
      · exact ⟨B + 1, h, hb⟩
      · exact exists_max P B hex fun n hn => by have := hb n hn; have : n ≠ B + 1 := fun he => h (he ▸ hn); omega

theorem le_sum {f : ι → Nat} : ∀ {l : List ι} {k : ι}, k ∈ l → f k ≤ (l.map f).sum
  | [], _, hk => nomatch hk
  | _ :: _, _, hk => (List.mem_cons.mp hk).elim (fun h => by subst h; simp) fun h => by have := le_sum (f := f) h; simp; omega

end Lemmas

section Inv
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable {S0 : ι → σ} {m0 : α → V}

theorem memInvP_start : MemInvP K S0 m0 (XCfg.start S0 m0 : XCfg σ α V T C ι) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ ⟨_, _, _, _, _, _, _, h1, _⟩ => by simp [XCfg.start] at h1⟩

private theorem memInvP_keep {y z : XCfg σ α V T C ι} (hm : MemInvP K S0 m0 y)
    (hWy : Wf K S0 m0 y) (heq : z.m = y.m) (hsuf : ∀ j ∈ K.ids, y.H j <:+ z.H j)
    (hW : ∀ j ∈ K.ids, ∀ b n, WrAt K S0 m0 j (z.H j) b n → WrAt K S0 m0 j (y.H j) b n)
    (hrep : ∀ j ∈ K.ids, ∀ mj, replay K j (S0 j, m0) (y.H j) = some (y.S j, mj) →
      replay K j (S0 j, m0) (z.H j) = some (z.S j, mj)) : MemInvP K S0 m0 z := by
  refine ⟨fun b hb => heq ▸ hm.1 b fun j hj n h => hb j hj n (wrAt_mono K h (hsuf j hj)),
    fun b j hj n mj hw hmax hrj => ?_⟩
  obtain ⟨⟨mj', hr'⟩, _⟩ := hWy j hj; rw [hrep j hj mj' hr'] at hrj; cases hrj
  exact heq ▸ hm.2 b j hj n mj (hW j hj b n hw) (fun k hk n' hk' => hmax k hk n' (wrAt_mono K hk' (hsuf k hk))) hr'

theorem memInvP_step {Hc : ι → List (Ev V T C ι)} (hrf : PhaseRaceFree K S0 m0 Hc)
    {y z : XCfg σ α V T C ι} (hWy : Wf K S0 m0 y) (hGy : GInv K y) (hs : XStep K y z)
    (hsuf : ∀ i ∈ K.ids, z.H i <:+ Hc i) (hm : MemInvP K S0 m0 y) : MemInvP K S0 m0 z := by
  have hsufY : ∀ j ∈ K.ids, y.H j <:+ z.H j := fun j _ => xstep_suffix K hs j
  cases hs with
  | @rd S m H i a k hi hst =>
    obtain ⟨⟨mi, hrep⟩, _⟩ := hWy i hi
    refine memInvP_keep K hm hWy rfl hsufY (fun j _ b n hw => ?_) (fun j _ mj hj => ?_)
    · by_cases hji : j = i
      · subst hji; simp only [upd_same] at hw
        exact (wrAt_cons K hrep hw).resolve_right fun ⟨⟨_, _, h⟩, _⟩ => by rw [hst] at h; cases h
      · simpa [upd, hji] using hw
    · by_cases hji : j = i
      · subst hji; rw [hrep] at hj; cases hj; simp [upd, replay_cons, hrep, rstep, hst]
      · simpa [upd, hji] using hj
  | @wr S m H i a v nx hi hst =>
    obtain ⟨⟨mi, hrep⟩, _⟩ := hWy i hi
    have hWi : WrAt K S0 m0 i (Hc i) a (ph (H i)) :=
      wrAt_mono K ⟨[], .wr, H i, S i, mi, v, nx, rfl, hrep, hst, rfl⟩ (by simpa [upd] using hsuf i hi)
    have hlow : ∀ k ∈ K.ids, k ≠ i → ∀ n', WrAt K S0 m0 k (H k) a n' → n' < ph (H i) := fun k hk hki n' hw => by
      obtain ⟨hg, hne⟩ := hrf i hi k hk (Ne.symm hki) a _ n' hWi (.inr (wrAt_mono K hw (by simpa [upd, hki] using hsuf k hk)))
      have := wrAt_le K hw; have : ph (H k) ≤ ph (H i) := ph_le_live K hGy hi hk hg.symm (by simp [hst]); omega
    have hW : ∀ j ∈ K.ids, ∀ b n, WrAt K S0 m0 j (upd H i (.wr :: H i) j) b n →
        WrAt K S0 m0 j (H j) b n ∨ (j = i ∧ b = a ∧ n = ph (H i)) := fun j _ b n hw => by
      by_cases hji : j = i
      · subst hji; simp only [upd_same] at hw
        rcases wrAt_cons K hrep hw with h | ⟨⟨_, _, h⟩, hn⟩
        · exact .inl h
        · rw [hst] at h; cases h; exact .inr ⟨rfl, rfl, hn⟩
      · exact .inl (by simpa [upd, hji] using hw)
    have hself : WrAt K S0 m0 i (upd H i (.wr :: H i) i) a (ph (H i)) := by
      simp only [upd_same]; exact ⟨[], .wr, H i, S i, mi, v, nx, rfl, hrep, hst, rfl⟩
    refine ⟨fun b hb => ?_, fun b j hj n mj hw hmax hrj => ?_⟩
    · by_cases hba : b = a
      · subst hba; exact absurd hself (hb i hi (ph (H i)))
      · show upd m a v b = m0 b; rw [upd_other _ _ hba]
        exact hm.1 b fun j hj n h => hb j hj n (wrAt_mono K h (hsufY j hj))
    · by_cases hji : j = i
      · subst hji; simp only [upd_same, replay_cons, hrep, Option.bind_some, rstep, hst] at hrj; cases hrj
        by_cases hba : b = a
        · subst hba; simp
        · dsimp only; rw [upd_other _ _ hba, upd_other _ _ hba]
          exact hm.2 b j hj n mi ((hW j hj b n hw).resolve_right fun h => hba h.2.1)
            (fun k hk n' hk' => hmax k hk n' (wrAt_mono K hk' (hsufY k hk))) hrep
      · have hwj := (hW j hj b n hw).resolve_right fun h => hji h.1
        by_cases hba : b = a
        · subst hba; have := hlow j hj hji n hwj; have := hmax i hi (ph (H i)) hself; omega
        · dsimp only; rw [upd_other _ _ hba]
          exact hm.2 b j hj n mj hwj (fun k hk n' hk' => hmax k hk n' (wrAt_mono K hk' (hsufY k hk)))
            (by simpa [upd, hji] using hrj)
  | @coll S m H g t _ _ =>
    refine memInvP_keep K hm hWy rfl hsufY (fun j hj b n hw => ?_) (fun j hj mj hrep => ?_)
    · cases hp : part K S g j with
      | none => simpa only [fireH_of_none K hp] using hw
      | some _ =>
        obtain ⟨_, _, _, _, hstj⟩ := part_eq_some K hp; obtain ⟨⟨_, hrep⟩, _⟩ := hWy j hj
        simp only [fireH_of_some K hp] at hw
        exact (wrAt_cons K hrep hw).resolve_right fun ⟨⟨_, _, h⟩, _⟩ => by rw [hstj] at h; cases h
    · cases hp : part K S g j with
      | none => simpa only [fireH_of_none K hp, fire_of_none K hp] using hrep
      | some _ =>
        obtain ⟨_, hg, _, _, hstj⟩ := part_eq_some K hp
        simp only [fireH_of_some K hp, fire_of_coll K hj hg hstj, replay_cons, hrep, rstep, hstj, Option.bind_some]

end Inv

section Track
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable {S0 : ι → σ} {m0 : α → V}

def Follows (S0 : ι → σ) (m0 : α → V) (c x : XCfg σ α V T C ι) : Prop :=
  XStar K (XCfg.start S0 m0) x ∧ (∀ i ∈ K.ids, x.H i <:+ c.H i) ∧ MemInvP K S0 m0 x

theorem mem_of_max {x : XCfg σ α V T C ι} (hm : MemInvP K S0 m0 x) {a : α} {j : ι}
    (hj : j ∈ K.ids) {n : Nat} (hw : WrAt K S0 m0 j (x.H j) a n)
    (hmax : ∀ k ∈ K.ids, ∀ n', WrAt K S0 m0 k (x.H k) a n' → n' ≤ n) {mj : α → V}
    (hrep : replay K j (S0 j, m0) (x.H j) = some (x.S j, mj)) : x.m a = mj a :=
  hm.2 a j hj n mj hw hmax hrep

theorem view_same {c x y : XCfg σ α V T C ι} (hWc : Wf K S0 m0 c) (hGx : GInv K x) {i j : ι}
    (hi : i ∈ K.ids) (hj : j ∈ K.ids) (hg : K.gid j = K.gid i) (hlive : K.step (x.S i) ≠ .halt)
    (hxc : x.H j <:+ c.H j) (hxy : x.H j <:+ y.H j) (hyc : y.H j <:+ c.H j) {a : α}
    (hlow : ∀ n, WrAt K S0 m0 j (y.H j) a n → n < ph (x.H i))
    {mx my : α → V} (hrx : replay K j (S0 j, m0) (x.H j) = some (x.S j, mx))
    (hry : replay K j (S0 j, m0) (y.H j) = some (y.S j, my)) : mx a = my a := by
  by_cases hhalt : K.step (x.S j) = .halt
  · have hyx : y.H j <:+ x.H j := stopped_eq K hWc hj hxc hrx (.inl hhalt) ▸ hyc
    rw [hyx.eq_of_length (Nat.le_antisymm hyx.length_le hxy.length_le), hrx] at hry
    exact congrFun (Prod.mk.inj (Option.some.inj hry)).2 a
  · have heq := Nat.le_antisymm (ph_le_live K hGx hi hj hg hlive) (ph_le_live K hGx hj hi hg.symm hhalt)
    obtain ⟨q, hq⟩ := hxy; rw [← hq] at hry
    by_cases hne : my a = mx a
    · exact hne.symm
    · obtain ⟨n, hw, hn⟩ := view_extend K hrx hry hne; have := hlow n (hq ▸ hw); omega

theorem value_at_read {c x y : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S) (hrf : PhaseRaceFree K S0 m0 c.H)
    (hx : Follows K S0 m0 c x) (hy : Follows K S0 m0 c y) {i : ι} (hi : i ∈ K.ids) (hxy : x.H i = y.H i)
    {a : α} {k : V → σ} (hst : K.step (x.S i) = .rd a k) : x.m a = y.m a := by
  obtain ⟨hWc, _⟩ := xstar_inv K S0 m0 hc
  obtain ⟨hxr, hxs, hxm⟩ := hx; obtain ⟨hyr, hys, hym⟩ := hy
  obtain ⟨hWx, hGx⟩ := xstar_inv K S0 m0 hxr; obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hyr
  obtain ⟨⟨mx, hrx⟩, _⟩ := hWx i hi; obtain ⟨⟨my, hry⟩, _⟩ := hWy i hi
  have hSi : y.S i = x.S i := by rw [← hxy, hrx] at hry; exact (Prod.mk.inj (Option.some.inj hry)).1.symm
  have hlx : K.step (x.S i) ≠ .halt := by simp [hst]
  have hly : K.step (y.S i) ≠ .halt := hSi ▸ hlx
  obtain ⟨q0, e0, _, hce, _⟩ := next_ev K hWc hcs hi (hxs i hi) hrx (by simp [hst])
  have hRd : RdAt K S0 m0 i (c.H i) a (ph (x.H i)) := ⟨q0, e0, x.H i, x.S i, mx, k, hce, hrx, hst, rfl⟩
  have hpy : ph (y.H i) = ph (x.H i) := by rw [hxy]
  have hother : ∀ z : XCfg σ α V T C ι, GInv K z → (∀ j ∈ K.ids, z.H j <:+ c.H j) →
      K.step (z.S i) ≠ .halt → ph (z.H i) = ph (x.H i) →
      ∀ j ∈ K.ids, j ≠ i → ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i) ∧ K.gid j = K.gid i :=
    fun z hGz hzs hlz hpz j hj hji n hw => by
      obtain ⟨hg, hne⟩ := hrf j hj i hi hji a n _ (wrAt_mono K hw (hzs j hj)) (.inl hRd)
      have := wrAt_le K hw; have := ph_le_live K hGz hi hj hg hlz; exact ⟨by omega, hg⟩
  have hox := hother x hGx hxs hlx rfl; have hoy := hother y hGy hys hly hpy
  by_cases hA : WrAt K S0 m0 i (x.H i) a (ph (x.H i))
  · have hmax : ∀ z : XCfg σ α V T C ι, z.H i = x.H i →
        (∀ j ∈ K.ids, j ≠ i → ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i) ∧ K.gid j = K.gid i) →
        ∀ j ∈ K.ids, ∀ n', WrAt K S0 m0 j (z.H j) a n' → n' ≤ ph (x.H i) := fun z hz ho j hj n' hw => by
      by_cases hji : j = i
      · subst hji; rw [hz] at hw; exact wrAt_le K hw
      · exact Nat.le_of_lt (ho j hj hji n' hw).1
    rw [mem_of_max K hxm hi hA (hmax x rfl hox) hrx, mem_of_max K hym hi (hxy ▸ hA) (hmax y hxy.symm hoy) hry]
    rw [← hxy, hrx] at hry; exact congrFun (Prod.mk.inj (Option.some.inj hry)).2 a
  · have hbelow : ∀ z : XCfg σ α V T C ι, z.H i = x.H i →
        (∀ j ∈ K.ids, j ≠ i → ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i) ∧ K.gid j = K.gid i) →
        ∀ j ∈ K.ids, ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i) := fun z hz ho j hj n hw => by
      by_cases hji : j = i
      · subst hji; rw [hz] at hw; have := wrAt_le K hw
        exact Nat.lt_of_le_of_ne this fun he => hA (he ▸ hw)
      · exact (ho j hj hji n hw).1
    have hbx := hbelow x rfl hox; have hby := hbelow y hxy.symm hoy
    let P : Nat → Prop := fun n => n < ph (x.H i) ∧ ∃ j ∈ K.ids, WrAt K S0 m0 j (c.H j) a n
    by_cases hex : ∃ n, P n
    · obtain ⟨n, ⟨hn, j, hj, hwj⟩, hmaxP⟩ := exists_max P (ph (x.H i)) hex fun _ hn => Nat.le_of_lt hn.1
      have hgj : K.gid j = K.gid i := if hji : j = i then hji ▸ rfl else (hrf j hj i hi hji a n _ hwj (.inl hRd)).1
      have hdone : ∀ z : XCfg σ α V T C ι, Wf K S0 m0 z → GInv K z →
          (∀ j ∈ K.ids, z.H j <:+ c.H j) → K.step (z.S i) ≠ .halt → ph (z.H i) = ph (x.H i) →
          WrAt K S0 m0 j (z.H j) a n := fun z hWz hGz hzs hlz hpz => by
        obtain ⟨q, e, p, s, mi, v, nx, h1, h2, h3, h4⟩ := hwj
        obtain ⟨r, hr⟩ := phase_closed K hWc hWz hGz hi hj hgj hlz (hzs j hj) h1 (by omega)
        exact ⟨r, e, p, s, mi, v, nx, hr.symm, h2, h3, h4⟩
      have hm : ∀ z : XCfg σ α V T C ι, (∀ j ∈ K.ids, z.H j <:+ c.H j) →
          (∀ j ∈ K.ids, ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i)) →
          ∀ k ∈ K.ids, ∀ n', WrAt K S0 m0 k (z.H k) a n' → n' ≤ n :=
        fun _ hzs hb k hk n' hw => hmaxP n' ⟨hb k hk n' hw, k, hk, wrAt_mono K hw (hzs k hk)⟩
      obtain ⟨⟨_, hrjx⟩, _⟩ := hWx j hj; obtain ⟨⟨_, hrjy⟩, _⟩ := hWy j hj
      rw [mem_of_max K hxm hj (hdone x hWx hGx hxs hlx rfl) (hm x hxs hbx) hrjx,
        mem_of_max K hym hj (hdone y hWy hGy hys hly hpy) (hm y hys hby) hrjy]
      rcases Nat.le_total (x.H j).length (y.H j).length with hl | hl
      · exact view_same K hWc hGx hi hj hgj hlx (hxs j hj) (List.suffix_of_suffix_length_le (hxs j hj) (hys j hj) hl) (hys j hj) (hby j hj) hrjx hrjy
      · exact (view_same K hWc hGy hi hj hgj hly (hys j hj) (List.suffix_of_suffix_length_le (hys j hj) (hxs j hj) hl) (hxs j hj) (fun n hw => hpy ▸ hbx j hj n hw) hrjy hrjx).symm
    · have hnone : ∀ z : XCfg σ α V T C ι, (∀ j ∈ K.ids, z.H j <:+ c.H j) →
          (∀ j ∈ K.ids, ∀ n, WrAt K S0 m0 j (z.H j) a n → n < ph (x.H i)) →
          ∀ j ∈ K.ids, ∀ n, ¬ WrAt K S0 m0 j (z.H j) a n :=
        fun _ hzs hb j hj n hw => hex ⟨n, hb j hj n hw, j, hj, wrAt_mono K hw (hzs j hj)⟩
      rw [hxm.1 a (hnone x hxs hbx), hym.1 a (hnone y hys hby)]

theorem readsP {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S) (hrf : PhaseRaceFree K S0 m0 c.H) {z : XCfg σ α V T C ι}
    (hz : XStar K (XCfg.start S0 m0) z) :
    (∀ i ∈ K.ids, z.H i <:+ c.H i) → MemInvP K S0 m0 z ∧
      ∀ i ∈ K.ids, ∀ q v p, z.H i = q ++ .rd v :: p → ∀ y, Follows K S0 m0 c y → y.H i = p →
        ∃ a k, K.step (y.S i) = .rd a k ∧ y.m a = v := by
  induction hz with
  | refl => exact fun _ => ⟨memInvP_start K, fun _ _ _ _ _ h => by simp [XCfg.start] at h⟩
  | @tail y z hy hs ih =>
    intro hsuf; obtain ⟨hmem, hrd⟩ := ih fun i hi => (xstep_suffix K hs i).trans (hsuf i hi)
    obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hy
    refine ⟨memInvP_step K hrf hWy hGy hs hsuf hmem, ?_⟩
    have hfy : Follows K S0 m0 c y := ⟨hy, fun i hi => (xstep_suffix K hs i).trans (hsuf i hi), hmem⟩
    cases hs with
    | @rd S _ _ i a k _ hst =>
      intro j hj q v p h y' hy' hp
      by_cases hji : j = i
      · subst hji; simp only [upd_same] at h
        rcases cons_eq_append_cons h with ⟨_, he, hp'⟩ | ⟨q', _, h'⟩
        · cases he; subst hp'
          obtain ⟨⟨_, hrep⟩, _⟩ := hWy j hj; obtain ⟨⟨_, hrep'⟩, _⟩ := (xstar_inv K S0 m0 hy'.1).1 j hj
          rw [hp, hrep] at hrep'
          exact ⟨a, k, (Prod.mk.inj (Option.some.inj hrep')).1.symm ▸ hst, (value_at_read K hc hcs hrf hfy hy' hj hp.symm hst).symm⟩
        · exact hrd j hj q' v p h' y' hy' hp
      · simp only [upd, hji, ite_false] at h; exact hrd j hj q v p h y' hy' hp
    | @wr _ _ _ i _ _ _ _ _ =>
      intro j hj q v p h y' hy' hp
      by_cases hji : j = i
      · subst hji; simp only [upd_same] at h
        rcases cons_eq_append_cons h with ⟨_, he, _⟩ | ⟨q', _, h'⟩
        · cases he
        · exact hrd j hj q' v p h' y' hy' hp
      · simp only [upd, hji, ite_false] at h; exact hrd j hj q v p h y' hy' hp
    | @coll S _ _ g _ _ _ =>
      intro j hj q v p h y' hy' hp
      cases hpj : part K S g j with
      | none => simp only [fireH_of_none K hpj] at h; exact hrd j hj q v p h y' hy' hp
      | some _ =>
        simp only [fireH_of_some K hpj] at h
        rcases cons_eq_append_cons h with ⟨_, he, _⟩ | ⟨q', _, h'⟩
        · cases he
        · exact hrd j hj q' v p h' y' hy' hp

theorem trackP {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S) (hrf : PhaseRaceFree K S0 m0 c.H) {y : XCfg σ α V T C ι}
    (hy : XStar K (XCfg.start S0 m0) y) :
    (∀ i ∈ K.ids, y.H i <:+ c.H i) ∧ MemInvP K S0 m0 y := by
  obtain ⟨hWc, hGc⟩ := xstar_inv K S0 m0 hc
  have hrd := (readsP K hc hcs hrf hc fun _ _ => List.suffix_refl _).2
  induction hy with
  | refl => exact ⟨fun _ _ => by simp [XCfg.start], memInvP_start K⟩
  | @tail y z hy hs ih =>
    obtain ⟨hsuf, hmem⟩ := ih; obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hy
    have hsuf' : ∀ i ∈ K.ids, z.H i <:+ c.H i := by
      cases hs with
      | @rd S m H i a k hi hst =>
        obtain ⟨⟨_, hrep⟩, _⟩ := hWy i hi
        obtain ⟨q, _, _, hce, hr⟩ := next_ev K hWc hcs hi (hsuf i hi) hrep (by simp [hst])
        obtain ⟨v, rfl, _⟩ := rstep_rd K hst hr
        obtain ⟨_, _, hst', hv⟩ := hrd i hi q v (H i) hce _ ⟨hy, hsuf, hmem⟩ rfl
        rw [hst] at hst'; cases hst'
        intro j hj; by_cases hji : j = i
        · subst hji; have hv' : m a = v := hv; simp only [upd_same, hv']; exact ⟨q, hce.symm⟩
        · simp only [upd, hji, ite_false]; exact hsuf j hj
      | @wr S m H i a v n hi hst =>
        obtain ⟨⟨_, hrep⟩, _⟩ := hWy i hi
        obtain ⟨q, _, _, hce, hr⟩ := next_ev K hWc hcs hi (hsuf i hi) hrep (by simp [hst])
        obtain ⟨rfl, _⟩ := rstep_wr K hst hr
        intro j hj; by_cases hji : j = i
        · subst hji; simp only [upd_same]; exact ⟨q, hce.symm⟩
        · simp only [upd, hji, ite_false]; exact hsuf j hj
      | @coll S _ _ g _ hex hall =>
        have hnext := coll_next K hWc hGc hcs hWy hGy hsuf hex hall
        intro j hj; cases hp : part K S g j with
        | none => simp only [fireH_of_none K hp]; exact hsuf j hj
        | some cj => simp only [fireH_of_some K hp]; obtain ⟨q, hq⟩ := hnext j hj cj hp; exact ⟨q, hq.symm⟩
    exact ⟨hsuf', memInvP_step K hrf hWy hGy hs hsuf' hmem⟩

theorem final_eq {c x y : XCfg σ α V T C ι} (hx : Follows K S0 m0 c x)
    (hy : Follows K S0 m0 c y) (hH : ∀ j ∈ K.ids, x.H j = y.H j) : x.m = y.m := by
  obtain ⟨hxr, _, hxm⟩ := hx; obtain ⟨hyr, _, hym⟩ := hy
  obtain ⟨hWx, _⟩ := xstar_inv K S0 m0 hxr; obtain ⟨hWy, _⟩ := xstar_inv K S0 m0 hyr
  funext a
  by_cases hex : ∃ n, ∃ j ∈ K.ids, WrAt K S0 m0 j (x.H j) a n
  · obtain ⟨n, ⟨j, hj, hw⟩, hmax⟩ := exists_max (fun n => ∃ j ∈ K.ids, WrAt K S0 m0 j (x.H j) a n)
      ((K.ids.map fun k => ph (x.H k)).sum) hex fun _ ⟨_, hk, hw⟩ => Nat.le_trans (wrAt_le K hw) (le_sum (f := fun k => ph (x.H k)) hk)
    have hmx : ∀ k ∈ K.ids, ∀ n', WrAt K S0 m0 k (x.H k) a n' → n' ≤ n := fun k hk n' hw => hmax n' ⟨k, hk, hw⟩
    obtain ⟨⟨_, hrx⟩, _⟩ := hWx j hj; obtain ⟨⟨_, hry⟩, _⟩ := hWy j hj
    rw [mem_of_max K hxm hj hw hmx hrx, mem_of_max K hym hj (hH j hj ▸ hw) (fun k hk n' h => hmx k hk n' (hH k hk ▸ h)) hry]
    rw [← hH j hj, hrx] at hry; exact congrFun (Prod.mk.inj (Option.some.inj hry)).2 a
  · have hn : ∀ j ∈ K.ids, ∀ n, ¬ WrAt K S0 m0 j (x.H j) a n := fun j hj n h => hex ⟨n, j, hj, h⟩
    rw [hxm.1 a hn, hym.1 a fun j hj n h => hn j hj n (hH j hj ▸ h)]

theorem epoch_det_sg {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S) (hrf : PhaseRaceFree K S0 m0 c.H)
    {d : Config σ α V ι} (hd : Star (WStep K) (S0, m0) d) (hds : Stopped K d.1) :
    d = (c.S, c.m) := by
  obtain ⟨y, hy, rfl⟩ := lift K (XCfg.start S0 m0) hd
  obtain ⟨hsuf, hmem⟩ := trackP K hc hcs hrf hy; obtain ⟨hsufc, hmemc⟩ := trackP K hc hcs hrf hc
  obtain ⟨hH, hS⟩ := epoch_det_SH K hc hy hsuf hds
  have hm := final_eq K ⟨hy, hsuf, hmem⟩ ⟨hc, hsufc, hmemc⟩ fun j hj => (hH j hj).symm
  show (y.S, y.m) = (c.S, c.m); rw [hS, hm]

end Track

section Main
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

inductive RunP : (ι → σ) → (α → V) → Config σ α V ι → Prop
  | last {S0 : ι → σ} {m0 : α → V} (c : XCfg σ α V T C ι) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, K.step (c.S i) = .halt) →
      PhaseRaceFree K S0 m0 c.H → RunP S0 m0 (c.S, c.m)
  | next {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (c : XCfg σ α V T C ι) (t : T) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, ∃ n, K.step (c.S i) = .bar t n) →
      PhaseRaceFree K S0 m0 c.H → RunP (barFire K c.S) c.m fin → RunP S0 m0 fin

theorem phased_det_sg (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : RunP K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → (∀ i ∈ K.ids, K.step (d.1 i) = .halt) → d = fin := by
  induction hr with
  | last c hc hch hrf =>
    exact fun d hd hdh => phased_last_of K hne
      (fun _ hd' hds' => epoch_det_sg K hc (fun i hi => .inl (hch i hi)) hrf hd' hds') hch hd hdh
  | next c t hc hcb hrf _ ih =>
    exact fun d hd hdh => phased_next_of K hne
      (fun _ hd' hds' => epoch_det_sg K hc (fun i hi => .inr ⟨t, hcb i hi⟩) hrf hd' hds') hcb ih hd hdh

end Main

end AIRLean.SimdPhases
