import AIRLean.Sem.Group
import AIRLean.Sem.GroupEval
import AIRLean.Model.Phases

/-!
# The scheduler is an execution of `Phases`

Connects `Group.loop` to `Phases.phased_det` via `Rel` (`act_sim`, `fireSg_sim`,
`fireBarrier_sim`) and `raceFree_of_table`.
-/

namespace AIRLean.Sem.Group
open AIRLean.Epoch (upd upd_same upd_other)
open AIRLean.Phases
open AIRLean.AccessSets (Acc Excl exclB exclB_iff)

set_option linter.unusedSectionVars false

/-! ## The model -/

structure MTh (σ M : Type) where
  y : Yield σ M
  i : Nat
  acc : Array UInt8

abbrev CA := Coll × Array Val

section Model
variable {σ M : Type} [Inhabited σ] (next : σ → Yield σ M)

def kstep (x : MTh σ M) : PAct (MTh σ M) Loc UInt8 Nat CA Out :=
  match x.y with
  | .load l n _ s k =>
    if x.i < n then
      .rd (l.add x.i) fun v =>
        if x.i + 1 < n then ⟨x.y, x.i + 1, x.acc.push v⟩ else ⟨next (k s ⟨x.acc.push v⟩), 0, #[]⟩
    else .halt
  | .store l bs _ s =>
    if x.i < bs.size then
      .wr (l.add x.i) bs.data[x.i]!
        (if x.i + 1 < bs.size then ⟨x.y, x.i + 1, x.acc⟩ else ⟨next s, 0, #[]⟩)
    else .halt
  | .coll site _ c args s k => .coll site (c, args) fun o => ⟨next (k s o), 0, #[]⟩
  | .barrier site _ _ s => .bar site ⟨next s, 0, #[]⟩
  | _ => .halt

def kernel (n : Nat) : Kernel (MTh σ M) Loc UInt8 Nat Nat CA Out Nat where
  step := kstep next
  gid j := j / SIMD
  comb _ cs j := match combine cs with | .ok o => o[j % SIMD]! | .error _ => default
  ids := List.range n

def toS (ths : Array (Yield σ M)) (j : Nat) : MTh σ M := ⟨ths[j]!, 0, #[]⟩

structure Lawful {M : Type} (mem : Mem M) (get : M → Loc → UInt8) : Prop where
  load : ∀ m l n bs, mem.load m l n = .ok bs →
    bs = ⟨((List.range n).map fun i => get m (l.add i)).toArray⟩
  store : ∀ m l bs m', mem.store m l bs = .ok m' →
    get m' = (List.range bs.size).foldl (fun f i => upd f (l.add i) bs.data[i]!) (get m)

def byteMem : Mem (Loc → UInt8) where
  load m l n := pure ⟨((List.range n).map fun i => m (l.add i)).toArray⟩
  store m l bs := pure ((List.range bs.size).foldl (fun f i => upd f (l.add i) bs.data[i]!) m)

end Model

/-! ## Access tables -/

def covers (r : Row) (a : Loc) : Prop :=
  r.loc.space = a.space ∧ r.loc.alloc = a.alloc ∧ r.loc.off ≤ a.off ∧ a.off < r.loc.off + r.size

instance (r : Row) (a : Loc) : Decidable (covers r a) := by unfold covers; infer_instance

def accsAt (log : List Row) (tg e : Nat) (a : Loc) : List Acc :=
  log.filterMap fun r =>
    if r.tg = tg ∧ r.epoch = e ∧ covers r a then
      some ⟨r.thread, r.kind, (r.val.data[a.off - r.loc.off]?.getD 0).toNat⟩
    else none

def TableExcl (log : List Row) : Prop := ∀ tg e a, Excl (accsAt log tg e a)

theorem tableExcl_iff (log : List Row) :
    TableExcl log ↔ ∀ tg e a, exclB (accsAt log tg e a) = true := by
  simp only [TableExcl, exclB_iff]

def Covered (log : List Row) (tg e j : Nat) (k : AccessSets.Kind) (a : Loc) : Prop :=
  ∃ r ∈ log, r.tg = tg ∧ r.epoch = e ∧ r.thread = j ∧ r.kind = k ∧ covers r a

theorem Covered.mono {L L' : List Row} {tg e j k a} (h : Covered L tg e j k a)
    (hs : ∀ r ∈ L, r ∈ L') : Covered L' tg e j k a :=
  let ⟨r, hr, h⟩ := h; ⟨r, hs r hr, h⟩

def FootInvP {T : Type} (K : Kernel T Loc UInt8 Nat Nat CA Out Nat) (S0 : Nat → T)
    (m0 : Loc → UInt8) (cov : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop)
    (H : Nat → List (Ev UInt8 Nat CA Nat)) : Prop :=
  ∀ i q ev p s mi, H i = q ++ ev :: p → replay K i (S0 i, m0) p = some (s, mi) →
    (∀ a k, K.step s = .rd a k → cov i p .r a) ∧ (∀ a v nx, K.step s = .wr a v nx → cov i p .w a)

def FootInv {T : Type} (K : Kernel T Loc UInt8 Nat Nat CA Out Nat) (S0 : Nat → T)
    (m0 : Loc → UInt8) (log : List Row) (tg e : Nat) (H : Nat → List (Ev UInt8 Nat CA Nat)) : Prop :=
  FootInvP K S0 m0 (fun i _ k a => Covered log tg e i k a) H

section Foot
variable {T : Type} (K : Kernel T Loc UInt8 Nat Nat CA Out Nat) {S0 : Nat → T} {m0 : Loc → UInt8}

theorem FootInvP.mono {cov cov' : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop}
    {H} (h : FootInvP K S0 m0 cov H) (hs : ∀ i p k a, cov i p k a → cov' i p k a) :
    FootInvP K S0 m0 cov' H := fun i q ev p s mi h1 h2 =>
  let ⟨a, b⟩ := h i q ev p s mi h1 h2
  ⟨fun x k hk => hs _ _ _ _ (a x k hk), fun x v n hk => hs _ _ _ _ (b x v n hk)⟩

theorem footInvP_start (cov : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop) :
    FootInvP K S0 m0 cov (XCfg.start S0 m0 : XCfg T Loc UInt8 Nat CA Nat).H := by
  intro _ _ _ _ _ _ h; simp [XCfg.start] at h

theorem footP_step {cov : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop}
    {x : XCfg T Loc UInt8 Nat CA Nat} (hW : Wf K S0 m0 x) (hF : FootInvP K S0 m0 cov x.H)
    (H' : Nat → List (Ev UInt8 Nat CA Nat))
    (hH : ∀ j, H' j = x.H j ∨ (j ∈ K.ids ∧ ∃ ev, H' j = ev :: x.H j ∧
      (∀ a k, K.step (x.S j) = .rd a k → cov j (x.H j) .r a) ∧
      (∀ a v nx, K.step (x.S j) = .wr a v nx → cov j (x.H j) .w a))) :
    FootInvP K S0 m0 cov H' := by
  intro j q e' p s mi hq hr
  rcases hH j with h | ⟨hj, _, h, hc⟩
  · exact hF j q e' p s mi (h ▸ hq) hr
  · rw [h] at hq
    rcases cons_eq_append_cons hq with ⟨_, _, hp⟩ | ⟨q', _, hq'⟩
    · subst hp; obtain ⟨⟨_, hrep⟩, _⟩ := hW j hj; rw [hrep] at hr; cases hr; exact hc
    · exact hF j q' e' p s mi hq' hr

theorem footP_cons {cov : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop}
    {x : XCfg T Loc UInt8 Nat CA Nat} (hW : Wf K S0 m0 x) (hF : FootInvP K S0 m0 cov x.H)
    {i : Nat} (hi : i ∈ K.ids) (ev : Ev UInt8 Nat CA Nat)
    (H' : Nat → List (Ev UInt8 Nat CA Nat))
    (hH : ∀ j, H' j = x.H j ∨ (j = i ∧ H' j = ev :: x.H j))
    (hc : (∀ a k, K.step (x.S i) = .rd a k → cov i (x.H i) .r a) ∧
      (∀ a v nx, K.step (x.S i) = .wr a v nx → cov i (x.H i) .w a)) :
    FootInvP K S0 m0 cov H' :=
  footP_step K hW hF H' fun j => (hH j).imp id fun ⟨e, h⟩ => ⟨e ▸ hi, ev, e ▸ h, e ▸ hc⟩

theorem footP_coll {cov : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop}
    {x : XCfg T Loc UInt8 Nat CA Nat} (hW : Wf K S0 m0 x) (hF : FootInvP K S0 m0 cov x.H)
    (g t : Nat) : FootInvP K S0 m0 cov (fireH K x.S x.H g t) :=
  footP_step K hW hF _ fun j => by
    cases hp : part K x.S g j with
    | none => exact .inl (fireH_of_none K hp)
    | some _ =>
      obtain ⟨hj, _, _, _, hst⟩ := part_eq_some K hp
      exact .inr ⟨hj, _, fireH_of_some K hp,
        (fun _ _ h => by rw [hst] at h; cases h), (fun _ _ _ h => by rw [hst] at h; cases h)⟩

theorem FootInv.mono {L L' : List Row} {tg e H} (h : FootInv K S0 m0 L tg e H)
    (hs : ∀ r ∈ L, r ∈ L') : FootInv K S0 m0 L' tg e H :=
  FootInvP.mono K h fun _ _ _ _ hc => hc.mono hs

theorem footInv_start (L : List Row) (tg e : Nat) :
    FootInv K S0 m0 L tg e (XCfg.start S0 m0 : XCfg T Loc UInt8 Nat CA Nat).H := footInvP_start K _

theorem foot_cons {L : List Row} {tg e : Nat} {x : XCfg T Loc UInt8 Nat CA Nat}
    (hW : Wf K S0 m0 x) (hF : FootInv K S0 m0 L tg e x.H) {i : Nat} (hi : i ∈ K.ids)
    (ev : Ev UInt8 Nat CA Nat) (H' : Nat → List (Ev UInt8 Nat CA Nat))
    (hH : ∀ j, H' j = x.H j ∨ (j = i ∧ H' j = ev :: x.H j))
    (hc : (∀ a k, K.step (x.S i) = .rd a k → Covered L tg e i .r a) ∧
      (∀ a v nx, K.step (x.S i) = .wr a v nx → Covered L tg e i .w a)) :
    FootInv K S0 m0 L tg e H' := footP_cons K hW hF hi ev H' hH hc

theorem foot_coll {L : List Row} {tg e : Nat} {x : XCfg T Loc UInt8 Nat CA Nat}
    (hW : Wf K S0 m0 x) (hF : FootInv K S0 m0 L tg e x.H) (g t : Nat) :
    FootInv K S0 m0 L tg e (fireH K x.S x.H g t) := footP_coll K hW hF g t

end Foot

theorem raceFree_of_table {T : Type} {K : Kernel T Loc UInt8 Nat Nat CA Out Nat}
    {S0 : Nat → T} {m0 : Loc → UInt8} {L Lf : List Row} {tg e : Nat}
    {H : Nat → List (Ev UInt8 Nat CA Nat)} (hF : FootInv K S0 m0 L tg e H)
    (hs : ∀ r ∈ L, r ∈ Lf) (hx : TableExcl Lf) : RaceFree K S0 m0 H := by
  intro i _ j _ hij a ⟨q, ev, p, s, mi, v, nx, h1, h2, h3⟩
  have mem_of : ∀ {t k}, Covered L tg e t k a → ∃ v, (⟨t, k, v⟩ : Acc) ∈ accsAt Lf tg e a := by
    intro t k ⟨r, hr, htg, he, hth, hk, hc⟩
    exact ⟨(r.val.data[a.off - r.loc.off]?.getD 0).toNat,
      List.mem_filterMap.mpr ⟨r, hs r hr, by simp [htg, he, hc, hth, hk]⟩⟩
  obtain ⟨_, hmw⟩ := mem_of ((hF i q ev p s mi h1 h2).2 a v nx h3)
  have hne : ∀ k, (∃ vv, (⟨j, k, vv⟩ : Acc) ∈ accsAt Lf tg e a) → False :=
    fun _ ⟨_, hm⟩ => hij (hx tg e a _ hmw rfl _ hm).symm
  exact ⟨fun ⟨q', ev', p', s', mi', k', h1', h2', h3'⟩ =>
      hne _ (mem_of ((hF j q' ev' p' s' mi' h1' h2').1 a k' h3')),
    fun ⟨q', ev', p', s', mi', v', nx', h1', h2', h3'⟩ =>
      hne _ (mem_of ((hF j q' ev' p' s' mi' h1' h2').2 a v' nx' h3'))⟩

/-! ## Arrays and point updates -/

theorem getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

theorem size_set! {α : Type} (a : Array α) (i : Nat) (v : α) : (a.set! i v).size = a.size :=
  Array.size_setIfInBounds

theorem foldl_set {α : Type} [Inhabited α] (F : Nat → α → α) :
    ∀ (l : List Nat) (a : Array α), l.Nodup →
      (l.foldl (fun a j => a.set! j (F j a[j]!)) a).size = a.size ∧
      ∀ i, (l.foldl (fun a j => a.set! j (F j a[j]!)) a)[i]! =
        if i ∈ l ∧ i < a.size then F i a[i]! else a[i]!
  | [], _, _ => by simp
  | j :: l, a, hnd => by
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨hs, hg⟩ := foldl_set F l (a.set! j (F j a[j]!)) hl
    simp only [List.foldl_cons]
    refine ⟨hs.trans (size_set! _ _ _), fun i => ?_⟩
    rw [hg i, size_set!, getElem!_set!]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij, show j ≠ i from fun h => hij h.symm]

theorem upd_upd {β γ : Type} [DecidableEq β] (f : β → γ) (b : β) (c c' : γ) :
    upd (upd f b c) b c' = upd f b c' := by funext x; by_cases h : x = b <;> simp [upd, h]

theorem upd_eq_self {β γ : Type} [DecidableEq β] {f : β → γ} {b : β} {c : γ} (h : f b = c) :
    upd f b c = f := by funext x; by_cases hx : x = b <;> simp [upd, hx, h]

theorem hist_upd {β : Type} (H : Nat → List β) (i : Nat) (ev : β) :
    ∀ j, upd H i (ev :: H i) j = H j ∨ (j = i ∧ upd H i (ev :: H i) j = ev :: H j) := fun j =>
  if h : j = i then by subst h; simp else by simp [h]

theorem eq_of_sorted : ∀ {l1 l2 : List Nat}, l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
    (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hm => absurd ((hm a).1 List.mem_cons_self) (by simp)
  | a :: l1, b :: l2, h1, h2, hm => by
    rw [List.pairwise_cons] at h1 h2
    have ha := (hm a).1 List.mem_cons_self; have hb := (hm b).2 List.mem_cons_self
    have hab : a = b := by
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha; · rfl
      rcases hb with rfl | hb; · rfl
      have := h2.1 a ha; have := h1.1 b hb; omega
    subst hab
    rw [eq_of_sorted h1.2 h2.2 fun x => by
      have hmx := hm x; simp only [List.mem_cons] at hmx
      exact ⟨fun hx => (hmx.1 (.inr hx)).elim (fun e => absurd (e ▸ h1.1 x hx) (Nat.lt_irrefl _)) id,
             fun hx => (hmx.2 (.inr hx)).elim (fun e => absurd (e ▸ h2.1 x hx) (Nat.lt_irrefl _)) id⟩]

theorem sgLanes_eq (n g : Nat) : sgLanes n g = (List.range n).filter (fun j => j / SIMD = g) := by
  apply eq_of_sorted ((List.pairwise_lt_range' _).filter _) (List.pairwise_lt_range.filter _)
  intro x
  simp only [List.mem_filter, List.mem_range', List.mem_range, decide_eq_true_eq]
  simp only [SIMD]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hn⟩; exact ⟨hn, by omega⟩
  · rintro ⟨hn, hg⟩; exact ⟨⟨x - 32 * g, by omega, by omega⟩, hn⟩

theorem sgLanes_nodup (n g : Nat) : (sgLanes n g).Nodup :=
  ((List.pairwise_lt_range' 1).filter _).imp Nat.ne_of_lt

/-! ## Multi-byte accesses -/

section Bytes
variable {σ M : Type} [Inhabited σ] (next : σ → Yield σ M) (n : Nat) {S0 : Nat → MTh σ M} {m0 : Loc → UInt8}

abbrev Cfg (σ M : Type) := XCfg (MTh σ M) Loc UInt8 Nat CA Nat

def readN (m : Loc → UInt8) (l : Loc) (i : Nat) : Array UInt8 :=
  ((List.range i).map fun t => m (l.add t)).toArray

theorem readN_succ (m : Loc → UInt8) (l : Loc) (i : Nat) :
    readN m l (i + 1) = (readN m l i).push (m (l.add i)) := by
  simp [readN, List.range_succ, List.push_toArray]

theorem byte_steps {cov : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop}
    {Inv : (Nat → List (Ev UInt8 Nat CA Nat)) → Prop}
    {x : Cfg σ M} {j cnt : Nat} (hj : j < n)
    (stF : Nat → MTh σ M) (memF : Nat → Loc → UInt8)
    (h0S : stF 0 = x.S j) (h0m : memF 0 = x.m)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : FootInvP (kernel next n) S0 m0 cov x.H) (hI0 : Inv x.H)
    (hstep : ∀ i < cnt, ∀ (S : Nat → MTh σ M) (m : Loc → UInt8) (H : Nat → List (Ev UInt8 Nat CA Nat)),
      S j = stF i → m = memF i → Inv H →
      ∃ ev, XStep (kernel next n) ⟨S, m, H⟩ ⟨upd S j (stF (i + 1)), memF (i + 1), upd H j (ev :: H j)⟩ ∧
        Inv (upd H j (ev :: H j)) ∧
        (∀ a k, (kernel next n).step (S j) = .rd a k → cov j (H j) .r a) ∧
        (∀ a v nx, (kernel next n).step (S j) = .wr a v nx → cov j (H j) .w a)) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j (stF cnt) ∧ y.m = memF cnt ∧
      FootInvP (kernel next n) S0 m0 cov y.H ∧ Inv y.H := by
  have hj' : j ∈ (kernel next n).ids := List.mem_range.mpr hj
  suffices h : ∀ i ≤ cnt, ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j (stF i) ∧
      y.m = memF i ∧ FootInvP (kernel next n) S0 m0 cov y.H ∧ Inv y.H from h cnt (Nat.le_refl _)
  intro i; induction i with
  | zero => exact fun _ => ⟨x, Star.refl _, by rw [h0S, upd_eq_self rfl], h0m.symm, hF, hI0⟩
  | succ i ih =>
    intro hi
    obtain ⟨⟨S, m, H⟩, hxy, hS, hm, hFy, hIy⟩ := ih (Nat.le_of_succ_le hi)
    simp only at hS hm hFy hIy
    obtain ⟨ev, hxs, hI', hcovR, hcovW⟩ := hstep i hi S m H (by rw [hS, upd_same]) hm hIy
    exact ⟨_, Star.tail hxy hxs, by simp [hS, upd_upd], rfl,
      footP_cons _ (xstar_inv _ S0 m0 (hstar.trans hxy)).1 hFy hj' ev _ (hist_upd H j ev) ⟨hcovR, hcovW⟩, hI'⟩

theorem load_stepsP {cov : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop}
    {Inv : (Nat → List (Ev UInt8 Nat CA Nat)) → Prop}
    {x : Cfg σ M} {j : Nat} (hj : j < n) {l : Loc} {cnt line : Nat} {s : σ} {k : σ → ByteArray → σ}
    (hx : x.S j = ⟨.load l cnt line s k, 0, #[]⟩) (hpos : 0 < cnt)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : FootInvP (kernel next n) S0 m0 cov x.H) (hI0 : Inv x.H)
    (hIrd : ∀ H v, Inv H → Inv (upd H j (.rd v :: H j)))
    (hcov : ∀ i < cnt, ∀ H, Inv H → cov j (H j) .r (l.add i)) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j ⟨next (k s ⟨readN x.m l cnt⟩), 0, #[]⟩ ∧
      y.m = x.m ∧ FootInvP (kernel next n) S0 m0 cov y.H ∧ Inv y.H := by
  let ld (i : Nat) : MTh σ M := if i < cnt then ⟨.load l cnt line s k, i, readN x.m l i⟩
    else ⟨next (k s ⟨readN x.m l cnt⟩), 0, #[]⟩
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := byte_steps next n (cnt := cnt) hj ld (fun _ => x.m)
    (by simp [ld, hpos, hx, readN]) rfl hstar hF hI0 fun i hi S m H hSj hm hIH => by
      have hst : (kernel next n).step (S j) = .rd (l.add i) fun v =>
          if i + 1 < cnt then ⟨.load l cnt line s k, i + 1, (readN x.m l i).push v⟩
          else ⟨next (k s ⟨(readN x.m l i).push v⟩), 0, #[]⟩ := by simp [hSj, ld, hi, kernel, kstep]
      have hnx : (if i + 1 < cnt then ⟨.load l cnt line s k, i + 1, (readN x.m l i).push (x.m (l.add i))⟩
          else ⟨next (k s ⟨(readN x.m l i).push (x.m (l.add i))⟩), 0, #[]⟩) = ld (i + 1) := by
        by_cases h2 : i + 1 < cnt
        · simp [ld, h2, readN_succ]
        · simp [ld, show cnt = i + 1 by omega, readN_succ]
      refine ⟨.rd (m (l.add i)), ?_, hIrd H _ hIH,
        fun _ _ h => by rw [hst] at h; cases h; exact hcov i hi H hIH,
        fun _ _ _ h => by rw [hst] at h; cases h⟩
      subst hm; simpa [hnx] using XStep.rd (H := H) (m := x.m) (List.mem_range.mpr hj) hst
  exact ⟨y, h1, by simpa [ld] using h2, h3, h4, h5⟩

theorem load_steps {L : List Row} {tg e : Nat} {x : Cfg σ M} {j : Nat} (hj : j < n)
    {l : Loc} {cnt line : Nat} {s : σ} {k : σ → ByteArray → σ}
    (hx : x.S j = ⟨.load l cnt line s k, 0, #[]⟩) (hpos : 0 < cnt)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : FootInv (kernel next n) S0 m0 L tg e x.H)
    (hcov : ∀ i < cnt, Covered L tg e j .r (l.add i)) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j ⟨next (k s ⟨readN x.m l cnt⟩), 0, #[]⟩ ∧
      y.m = x.m ∧ FootInv (kernel next n) S0 m0 L tg e y.H :=
  let ⟨y, h1, h2, h3, h4, _⟩ := load_stepsP next n (Inv := fun _ => True) hj hx hpos hstar hF trivial
    (fun _ _ _ => trivial) (fun i hi _ _ => hcov i hi)
  ⟨y, h1, h2, h3, h4⟩

def writeN (m : Loc → UInt8) (l : Loc) (bs : ByteArray) (i : Nat) : Loc → UInt8 :=
  (List.range i).foldl (fun f t => upd f (l.add t) bs.data[t]!) m

theorem writeN_succ (m : Loc → UInt8) (l : Loc) (bs : ByteArray) (i : Nat) :
    writeN m l bs (i + 1) = upd (writeN m l bs i) (l.add i) bs.data[i]! := by
  simp [writeN, List.range_succ]

theorem store_stepsP {cov : Nat → List (Ev UInt8 Nat CA Nat) → AccessSets.Kind → Loc → Prop}
    {Inv : (Nat → List (Ev UInt8 Nat CA Nat)) → Prop}
    {x : Cfg σ M} {j : Nat} (hj : j < n) {l : Loc} {bs : ByteArray} {line : Nat} {nx : σ}
    (hx : x.S j = ⟨.store l bs line nx, 0, #[]⟩) (hpos : 0 < bs.size)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : FootInvP (kernel next n) S0 m0 cov x.H) (hI0 : Inv x.H)
    (hIwr : ∀ H, Inv H → Inv (upd H j (.wr :: H j)))
    (hcov : ∀ i < bs.size, ∀ H, Inv H → cov j (H j) .w (l.add i)) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j ⟨next nx, 0, #[]⟩ ∧
      y.m = writeN x.m l bs bs.size ∧ FootInvP (kernel next n) S0 m0 cov y.H ∧ Inv y.H := by
  let wt (i : Nat) : MTh σ M := if i < bs.size then ⟨.store l bs line nx, i, #[]⟩ else ⟨next nx, 0, #[]⟩
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := byte_steps next n (cnt := bs.size) hj wt (writeN x.m l bs)
    (by simp [wt, hpos, hx]) rfl hstar hF hI0 fun i hi S m H hSj hm hIH => by
      have hst : (kernel next n).step (S j) = .wr (l.add i) bs.data[i]! (wt (i + 1)) := by
        simp [hSj, wt, hi, kernel, kstep]
      exact ⟨.wr, by simpa [hm, writeN_succ] using XStep.wr (H := H) (m := m) (List.mem_range.mpr hj) hst,
        hIwr H hIH, (fun _ _ h => by rw [hst] at h; cases h),
        (fun _ _ _ h => by rw [hst] at h; cases h; exact hcov i hi H hIH)⟩
  exact ⟨y, h1, by simpa [wt] using h2, h3, h4, h5⟩

theorem store_steps {L : List Row} {tg e : Nat} {x : Cfg σ M} {j : Nat} (hj : j < n)
    {l : Loc} {bs : ByteArray} {line : Nat} {nx : σ}
    (hx : x.S j = ⟨.store l bs line nx, 0, #[]⟩) (hpos : 0 < bs.size)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : FootInv (kernel next n) S0 m0 L tg e x.H)
    (hcov : ∀ i < bs.size, Covered L tg e j .w (l.add i)) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j ⟨next nx, 0, #[]⟩ ∧
      y.m = writeN x.m l bs bs.size ∧ FootInv (kernel next n) S0 m0 L tg e y.H :=
  let ⟨y, h1, h2, h3, h4, _⟩ := store_stepsP next n (Inv := fun _ => True) hj hx hpos hstar hF trivial
    (fun _ _ => trivial) (fun i hi _ _ => hcov i hi)
  ⟨y, h1, h2, h3, h4⟩

end Bytes

/-! ## Simulation of the executable moves -/

section Sim
variable {σ M : Type} [Inhabited σ] [Inhabited M] (next : σ → Yield σ M) (mem : Mem M) (get : M → Loc → UInt8)

structure Rel (n : Nat) (S0 : Nat → MTh σ M) (m0 : Loc → UInt8) (st : St σ M) (x : Cfg σ M) : Prop where
  size : st.ths.size = n
  hS : x.S = toS st.ths
  hm : x.m = get st.mem
  star : XStar (kernel next n) (XCfg.start S0 m0) x
  foot : FootInv (kernel next n) S0 m0 st.log.toList st.tg st.epoch x.H

theorem toS_set (ths : Array (Yield σ M)) {j : Nat} (hj : j < ths.size) (y : Yield σ M) :
    toS (ths.set! j y) = upd (toS ths) j ⟨y, 0, #[]⟩ := by
  funext i; simp only [toS]; rw [getElem!_set!]
  by_cases h : i = j
  · subst h; simp [hj]
  · simp [h, show j ≠ i from fun e => h e.symm, toS]

theorem not_lt_done {ths : Array (Yield σ M)} {j : Nat} (h : ¬ j < ths.size) :
    ths[j]! = .done default := by simp [getElem!_def, getElem?_neg ths j h]; rfl

theorem modify_eq {α : Type} [Inhabited α] (a : Array α) (j : Nat) (f : α → α) :
    a.modify j f = a.set! j (f a[j]!) := by
  apply Array.ext (by simp); intro i h1 _; rw [Array.getElem_modify]; simp only [Array.set!]
  by_cases h : j = i
  · subst h; simp [getElem!_def, getElem?_pos a j (by simpa using h1)]
  · rw [Array.getElem_setIfInBounds]; simp [h]; simpa using h1

theorem St.answer_eq (st : St σ M) (j : Nat) (a : ByteArray) :
    st.answer next j a = { st with ths := st.ths.set! j (Yield.answer next a st.ths[j]!) } := by
  simp [St.answer, modify_eq]

theorem map_ok {α β ε : Type} {x : Except ε α} {f : α → β} {b : β} (h : x.map f = .ok b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, by simpa [Except.map] using h⟩

theorem St.store_ok {st st' : St σ M} {l : Loc} {bs : ByteArray} (h : st.store mem l bs = .ok st') :
    ∃ m', mem.store st.mem l bs = .ok m' ∧ st' = { st with mem := m' } := by
  cases st; simp only [St.store] at h
  split at h
  · rename_i m' hm; cases h; exact ⟨m', hm, rfl⟩
  · cases h

theorem covered_row (L : List Row) (tg e j : Nat) (l : Loc) (cnt : Nat) (k : AccessSets.Kind)
    (v : ByteArray) : ∀ i < cnt, Covered (L ++ [⟨tg, e, l, cnt, k, v, j⟩]) tg e j k (l.add i) :=
  fun _ hi => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl, rfl, rfl,
    rfl, by simp [Loc.add], by simp [Loc.add]; omega⟩

theorem act_sim {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {st st' : St σ M} {x : Cfg σ M}
    {j : Nat} (hL : Lawful mem get) (hR : Rel next get n S0 m0 st x)
    (h : act next mem st j = .ok st') (hsy : st'.syncs = st.syncs) :
    ∃ y, XStar (kernel next n) x y ∧ Rel next get n S0 m0 st' y ∧ st'.tg = st.tg ∧
      st'.epoch = st.epoch ∧ st'.notes = st.notes ∧ (∀ r ∈ st.log.toList, r ∈ st'.log.toList) := by
  have hj : j < n := Classical.byContradiction fun hj => by
    have := not_lt_done (hR.size ▸ hj : ¬ j < st.ths.size); simp [act, this] at h
  have hjs : j < st.ths.size := hR.size ▸ hj
  have hx : x.S j = ⟨st.ths[j]!, 0, #[]⟩ := by rw [hR.hS]; rfl
  unfold act at h; dsimp only at h
  split at h
  · rename_i l cnt line s0 k hy
    split at h; · simp at h
    split at h; · simp at h
    rename_i hpos bs hld; simp only [Except.ok.injEq] at h; subst h
    obtain ⟨y, hxy, hyS, hym, hyF⟩ := load_steps next n hj (hy ▸ hx) (by omega) hR.star
      (FootInv.mono _ hR.foot fun _ hr => List.mem_append_left _ hr)
      (covered_row st.log.toList st.tg st.epoch j l cnt .r .empty)
    refine ⟨y, hxy, ⟨by simp [St.answer_eq, St.ev, St.row, hR.size], ?_,
      by simpa [St.answer_eq, St.ev, St.row, hR.hm] using hym, hR.star.trans hxy,
      by simpa [St.answer_eq, St.ev, St.row] using hyF⟩, rfl, rfl, rfl,
      fun _ hr => by simp [St.answer_eq, St.ev, St.row, hr]⟩
    rw [hyS, hR.hS]; simp only [St.answer_eq, St.ev, St.sev, St.row]
    rw [toS_set _ (by simpa using hjs), hy]; simp [Yield.answer, hR.hm, readN, ← hL.load _ _ _ _ hld]
  · rename_i l bs line nx hy
    split at h; · simp at h
    split at h; · simp at h
    rename_i hpos st1 hst; simp only [Except.ok.injEq] at h; subst h
    obtain ⟨m', hst', rfl⟩ := St.store_ok mem hst
    obtain ⟨y, hxy, hyS, hym, hyF⟩ := store_steps next n hj (hy ▸ hx) (by omega) hR.star
      (FootInv.mono _ hR.foot fun _ hr => List.mem_append_left _ hr)
      (covered_row st.log.toList st.tg st.epoch j l bs.size .w bs)
    refine ⟨y, hxy, ⟨by simp [St.answer_eq, St.ev, St.row, hR.size], ?_,
      by rw [hym, hR.hm]; simp [St.answer_eq, St.ev, St.row, writeN, hL.store _ _ _ _ hst'],
      hR.star.trans hxy, by simpa [St.answer_eq, St.ev, St.row] using hyF⟩, rfl, rfl, rfl,
      fun _ hr => by simp [St.answer_eq, St.ev, St.row, hr]⟩
    rw [hyS, hR.hS]; simp only [St.answer_eq, St.ev, St.sev, St.row]
    rw [toS_set _ (by simpa using hjs), hy]; rfl
  · (repeat' split at h) <;> first
      | (simp at h; done)
      | (simp only [Except.ok.injEq] at h; subst h; simp [St.answer_eq, St.ev, St.rowA] at hsy; done)
      | (rename_i hst; simp only [Except.ok.injEq] at h; subst h
         obtain ⟨_, -, rfl⟩ := St.store_ok mem hst; simp [St.answer_eq, St.ev, St.rowA] at hsy)
  · simp only [Except.ok.injEq] at h; subst h; simp [St.answer_eq] at hsy
  · simp at h
  · simp at h

theorem bestSite_mem {ths : Array (Yield σ M)} {lanes : List Nat} {site : Nat}
    (h : bestSite ths lanes = some site) :
    ∃ j ∈ lanes, ∃ prio c a s k, ths[j]! = .coll site prio c a s k := by
  let W (s : Nat) : Prop := ∃ j ∈ lanes, ∃ prio c a s' k, ths[j]! = .coll s prio c a s' k
  have key : ∀ (l : List Nat) (acc : Option (Nat × Nat)), (∀ j ∈ l, j ∈ lanes) →
      (∀ s p, acc = some (s, p) → W s) → ∀ s p,
      l.foldl (fun acc j => match ths[j]! with
        | .coll site prio .. => match acc with
          | some (_, p) => if prio < p then some (site, prio) else acc
          | none => some (site, prio)
        | _ => acc) acc = some (s, p) → W s := by
    intro l; induction l with
    | nil => exact fun _ _ h s p ha => h s p ha
    | cons j l ih =>
      intro acc hl hacc; apply ih _ (fun _ hx => hl _ (List.mem_cons_of_mem _ hx))
      intro s p ha; have hj := hl j List.mem_cons_self; dsimp only at ha
      split at ha
      · rename_i hy; split at ha
        · split at ha
          · cases ha; exact ⟨j, hj, _, _, _, _, _, hy⟩
          · exact hacc s p ha
        · cases ha; exact ⟨j, hj, _, _, _, _, _, hy⟩
      · exact hacc s p ha
  unfold bestSite at h; obtain ⟨⟨s, p⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  exact key lanes none (fun _ h => h) (by simp) s p hf

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: _, h => by
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr' fun _ hx => h _ (List.mem_cons_of_mem _ hx)]

theorem foldl_modify {α : Type} [Inhabited α] (F : Nat → α → α) (l : List Nat) (a : Array α)
    (hl : l.Nodup) :
    (l.foldl (fun a j => a.modify j (F j)) a).size = a.size ∧
      ∀ i, (l.foldl (fun a j => a.modify j (F j)) a)[i]! =
        if i ∈ l ∧ i < a.size then F i a[i]! else a[i]! := by
  rw [show (fun (a : Array α) j => a.modify j (F j)) = (fun a j => a.set! j (F j a[j]!))
    from funext fun a => funext fun j => modify_eq a j (F j)]
  exact foldl_set F l a hl

theorem fireSg_core {n : Nat} {st st' : St σ M} {x : Cfg σ M} {g : Nat}
    (hsize : st.ths.size = n) (hS0 : x.S = toS st.ths) (hm0 : x.m = get st.mem)
    (h : fireSg next st g = .ok st') (hno : st'.notes.size ≤ st.notes.size) :
    (bestSite st.ths (sgLanes st.ths.size g) = none ∧ st' = st) ∨
    (∃ site, bestSite st.ths (sgLanes st.ths.size g) = some site ∧
      let y : Cfg σ M := ⟨fire (kernel next n) x.S g site, x.m, fireH (kernel next n) x.S x.H g site⟩
      XStep (kernel next n) x y ∧ st'.ths.size = n ∧ y.S = toS st'.ths ∧ y.m = get st'.mem ∧
      st'.tg = st.tg ∧ st'.epoch = st.epoch ∧ st'.notes = st.notes ∧ st'.log = st.log ∧
      st'.syncs = st.syncs ∧
      ∀ j < n, j / SIMD = g → (∃ s, st.ths[j]! = .done s) ∨
        ∃ prio c a s k, st.ths[j]! = .coll site prio c a s k) := by
  let K := kernel next n; dsimp only [fireSg] at h
  split at h; · rename_i hnone; cases h; exact .inl ⟨hnone, rfl⟩
  rename_i site hbest; split at h; · cases h
  rename_i outs hcomb; simp only [Except.ok.injEq] at h; subst h
  dsimp only [St.sev] at hno; split at hno; · simp only [Array.size_push] at hno; omega
  rename_i hpart
  have hlane : ∀ j < n, j / SIMD = g → (∃ s, st.ths[j]! = .done s) ∨
      ∃ prio c a s k, st.ths[j]! = .coll site prio c a s k := fun j hj hg => by
    have := fun h' => hpart (List.any_eq_true.mpr ⟨j, by rw [sgLanes_eq]; simp [hsize, hj, hg], h'⟩)
    revert this; cases st.ths[j]! <;> simp
  have hS : ∀ j, x.S j = ⟨st.ths[j]!, 0, #[]⟩ := fun j => by rw [hS0]; rfl
  obtain ⟨j0, hj0, _, _, _, _, _, hy0⟩ := bestSite_mem hbest
  have hj0' : j0 < n ∧ j0 / SIMD = g := by rw [sgLanes_eq] at hj0; simpa [hsize] using hj0
  have hex : ∃ j ∈ K.ids, K.gid j = g ∧ ∃ c k, K.step (x.S j) = .coll site c k :=
    ⟨j0, List.mem_range.mpr hj0'.1, hj0'.2, _, _, by rw [hS j0, hy0]; rfl⟩
  have hall : ∀ j ∈ K.ids, K.gid j = g → K.step (x.S j) = .halt ∨
      ∃ c k, K.step (x.S j) = .coll site c k := fun j hj hg => by
    rw [hS j]; rcases hlane j (List.mem_range.mp hj) hg with ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rw [h]
    · exact .inl rfl
    · exact .inr ⟨_, _, rfl⟩
  obtain ⟨S, m, H⟩ := x; dsimp only at hS
  have hfold := foldl_modify (fireSlot next site outs) _ st.ths (sgLanes_nodup st.ths.size g)
  refine .inr ⟨site, hbest, XStep.coll (K := K) (H := H) (m := m) hex hall,
    by simpa [hsize] using hfold.1, ?_, hm0, rfl, rfl,
    by simp only [St.sev_notes]; split <;> first | contradiction | rfl, rfl, rfl, hlane⟩
  funext j; simp only [toS, St.sev_ths]; rw [hfold.2 j]
  have hcontribs : contribs K (part K S g) = collLanes st.ths (sgLanes st.ths.size g) site := by
    simp only [contribs, collLanes, sgLanes_eq, List.filterMap_filter, hsize]
    refine filterMap_congr' (l := List.range n) fun j hj => ?_
    have hj := List.mem_range.mp hj
    by_cases hg : j / SIMD = g
    · simp only [part, K, kernel, List.mem_range, hj, hg, true_and, decide_true, ↓reduceIte]; rw [hS j]
      rcases hlane j hj hg with ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> simp [kstep, PAct.collC]
    · simp [part, K, kernel, hg]
  split
  · rename_i hjl
    have hjn : j < n := hsize ▸ hjl.2
    have hg : j / SIMD = g := by
      have := hjl.1; rw [sgLanes_eq] at this; exact of_decide_eq_true (List.mem_filter.mp this).2
    rcases hlane j hjn hg with ⟨_, h⟩ | ⟨_, c', a', s', k', h⟩
    · rw [fire_of_none K (part_none_of_halt K (by rw [hS j, h]; rfl)), hS j, h]; rfl
    · have hk : K.step (S j) = .coll site (c', a') fun o => ⟨next (k' s' o), 0, #[]⟩ := by rw [hS j, h]; rfl
      rw [fire_of_coll K (List.mem_range.mpr hjn) hg hk]
      have hc : K.comb site (contribs K (part K S g)) j = outs[j % SIMD]! := by
        show (match combine (contribs K (part K S g)) with | .ok o => o[j % SIMD]! | .error _ => default) = _
        rw [hcontribs, hcomb]
      simp only [h, fireSlot, ↓reduceIte, hc]
  · rename_i hjl
    rw [fire_of_none K (part_none_of_not K fun ⟨hj, hg⟩ => hjl
      ⟨by rw [sgLanes_eq]; simp [hsize, List.mem_range.mp hj, show j / SIMD = g from hg],
       hsize ▸ List.mem_range.mp hj⟩), hS j]

theorem fireSg_sim {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {st st' : St σ M}
    {x : Cfg σ M} {g : Nat} (hR : Rel next get n S0 m0 st x) (h : fireSg next st g = .ok st')
    (hno : st'.notes.size ≤ st.notes.size) :
    ∃ y, XStar (kernel next n) x y ∧ Rel next get n S0 m0 st' y ∧ st'.tg = st.tg ∧
      st'.epoch = st.epoch ∧ st'.notes = st.notes ∧ st'.log = st.log ∧ st'.syncs = st.syncs := by
  rcases fireSg_core next get hR.size hR.hS hR.hm h hno with
    ⟨_, rfl⟩ | ⟨site, _, hxs, hsz, hS, hm, htg, hep, hnt, hlg, hsy, _⟩
  · exact ⟨x, Star.refl _, hR, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, Star.tail (Star.refl _) hxs,
      ⟨hsz, hS, hm, hR.star.tail hxs, htg ▸ hep ▸ hlg ▸ foot_coll _ (xstar_inv _ S0 m0 hR.star).1 hR.foot g site⟩,
      htg, hep, hnt, hlg, hsy⟩

/-! ## What every move keeps -/

def Ext (st st' : St σ M) : Prop :=
  st'.tg = st.tg ∧ st.syncs ≤ st'.syncs ∧ st.notes.size ≤ st'.notes.size ∧ st.log.toList <+: st'.log.toList

theorem Ext.refl (st : St σ M) : Ext st st := ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_refl _⟩

theorem Ext.trans {a b c : St σ M} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨h2.1.trans h1.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem act_ext {st st' : St σ M} {j : Nat} (h : act next mem st j = .ok st') : Ext st st' := by
  unfold act at h; dsimp only at h
  split at h <;> (repeat' split at h)
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq] at h; subst h
       simp [Ext, St.answer_eq, St.ev, St.row, St.rowA, List.prefix_append]; done)
    | (rename_i hst; simp only [Except.ok.injEq] at h; subst h
       obtain ⟨_, -, rfl⟩ := St.store_ok mem hst
       simp [Ext, St.answer_eq, St.ev, St.row, St.rowA, List.prefix_append])

theorem fireSg_ext {st st' : St σ M} {g : Nat} (h : fireSg next st g = .ok st') : Ext st st' := by
  dsimp only [fireSg] at h; split at h; · cases h; exact Ext.refl _
  split at h; · cases h
  simp only [Except.ok.injEq] at h; subst h
  exact ⟨rfl, Nat.le_refl _, by simp only [St.sev_notes]; split <;> simp, List.prefix_refl _⟩

theorem fireSgs_ext : ∀ {gs : List Nat} {st st' : St σ M},
    gs.foldlM (fireSg next) st = .ok st' → Ext st st'
  | [], _, _, h => by cases h; exact Ext.refl _
  | g :: _, st, _, h => by
    rw [List.foldlM_cons] at h
    cases h1 : fireSg next st g with
    | error _ => rw [h1] at h; cases h
    | ok _ => rw [h1] at h; exact (fireSg_ext next h1).trans (fireSgs_ext h)

theorem fireRound_ext {st st' : St σ M} (h : fireRound next st = .ok st') : Ext st st' := fireSgs_ext next h

theorem fireBarrier_ext {st st' : St σ M} (h : fireBarrier next st = .ok st') : Ext st st' := by
  dsimp only [fireBarrier, St.ev, St.sev] at h; split at h; · cases h
  simp only [Except.ok.injEq] at h; subst h
  exact ⟨rfl, Nat.le_refl _, by dsimp only; split <;> split <;> simp <;> omega, List.prefix_refl _⟩

theorem map_ne_stop {ε : Type} {x : Except ε (St σ M)} {rest : List Choice} {s : St σ M} {b : Bool} :
    x.map (Move.step · rest) ≠ .ok (.stop s b) := by cases x <;> simp [Except.map]

theorem wake_syncs {st st' : St σ M} (h : wake next mem st = some st') :
    Ext st st' ∧ st.syncs < st'.syncs := by
  unfold wake at h; dsimp only at h; split at h; · cases h
  simp only [Option.some.injEq] at h; subst h
  exact ⟨⟨rfl, Nat.le_succ _, Nat.le_refl _, List.prefix_refl _⟩, Nat.lt_succ_self _⟩

private theorem move_cases_wake {st st' : St σ M} {sch sch' : List Choice}
    (h : move next mem st sch = .ok (.step st' sch')) :
    (∃ c j, act next mem { st with cur := c } j = .ok st') ∨ (∃ g, fireSg next st g = .ok st') ∨
      fireRound next st = .ok st' ∨ fireBarrier next st = .ok st' ∨ wake next mem st = some st' := by
  unfold move at h; simp only [pick] at h; repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Move.step.injEq] at h
       obtain ⟨rfl, -⟩ := h; rename_i hw; exact .inr (.inr (.inr (.inr hw))))
    | (obtain ⟨_, ha, he⟩ := map_ok h; simp only [Move.step.injEq] at he; obtain ⟨rfl, -⟩ := he
       first | exact .inl ⟨_, _, ha⟩ | exact .inl ⟨st.cur, _, ha⟩
             | exact .inr (.inl ⟨_, ha⟩) | exact .inr (.inr (.inl ha))
             | exact .inr (.inr (.inr (.inl ha))))

theorem move_ext {st st' : St σ M} {sch sch' : List Choice}
    (h : move next mem st sch = .ok (.step st' sch')) : Ext st st' := by
  rcases move_cases_wake next mem h with ⟨_, _, ha⟩ | ⟨_, hg⟩ | hr | hb | hw
  · exact (act_ext next mem ha : Ext { st with cur := _ } st')
  · exact fireSg_ext next hg
  · exact fireRound_ext next hr
  · exact fireBarrier_ext next hb
  · exact (wake_syncs next mem hw).1

theorem move_done {st st' : St σ M} {sch : List Choice} {b : Bool}
    (h : move next mem st sch = .ok (.stop st' b)) :
    st' = st ∧ (b = true → ∀ j < st.ths.size, st.ths[j]!.isDone = true) := by
  unfold move at h; simp only [pick] at h; repeat' split at h
  all_goals first
    | exact absurd h map_ne_stop
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Move.stop.injEq] at h; obtain ⟨rfl, rfl⟩ := h
       refine ⟨rfl, fun hb j hj => ?_⟩
       first | exact absurd hb (by decide)
             | (rename_i hall; simpa [getElem!_def, getElem?_pos st.ths j hj] using Array.all_eq_true.mp hall j hj))

theorem loop_ext : ∀ {fuel : Nat} {st st' : St σ M} {sch : List Choice} {b : Bool},
    loop next mem fuel st sch = .ok (st', b) → Ext st st'
  | 0, _, _, _, _, h => by simp [loop] at h
  | _ + 1, _, _, _, _, h => by
    simp only [loop] at h; split at h; · simp at h
    · rename_i _ _ hm; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      rw [(move_done next mem hm).1]; exact Ext.refl _
    · rename_i _ _ hm; exact (move_ext next mem hm).trans (loop_ext h)

theorem fireSgs_sim {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} :
    ∀ {gs : List Nat} {st st' : St σ M} {x : Cfg σ M}, Rel next get n S0 m0 st x →
    gs.foldlM (fireSg next) st = .ok st' → st'.notes.size ≤ st.notes.size →
    ∃ y, XStar (kernel next n) x y ∧ Rel next get n S0 m0 st' y ∧ st'.tg = st.tg ∧
      st'.epoch = st.epoch ∧ st'.notes = st.notes ∧ st'.log = st.log ∧ st'.syncs = st.syncs
  | [], _, _, _, hR, h, _ => by cases h; exact ⟨_, Star.refl _, hR, rfl, rfl, rfl, rfl, rfl⟩
  | g :: _, st, _, _, hR, h, hno => by
    rw [List.foldlM_cons] at h
    cases h1 : fireSg next st g with
    | error _ => rw [h1] at h; cases h
    | ok _ =>
      rw [h1] at h
      obtain ⟨y, hxy, hR1, htg, hep, hnt, hlg, hsy⟩ :=
        fireSg_sim next get hR h1 (Nat.le_trans (fireSgs_ext next h).2.2.1 hno)
      obtain ⟨z, hyz, hR2, htg2, hep2, hnt2, hlg2, hsy2⟩ := fireSgs_sim hR1 h (hnt ▸ hno)
      exact ⟨z, hxy.trans hyz, hR2, htg2.trans htg, hep2.trans hep, hnt2.trans hnt, hlg2.trans hlg, hsy2.trans hsy⟩

theorem fireBarrier_sim {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {st st' : St σ M}
    {x : Cfg σ M} (hR : Rel next get n S0 m0 st x) (h : fireBarrier next st = .ok st')
    (hno : st'.notes.size ≤ st.notes.size) :
    ∃ t, (∀ j ∈ (kernel next n).ids, ∃ nx, (kernel next n).step (x.S j) = .bar t nx) ∧
      Rel next get n (barFire (kernel next n) x.S) x.m st'
        (XCfg.start (barFire (kernel next n) x.S) x.m) ∧
      st'.tg = st.tg ∧ st'.epoch = st.epoch + 1 ∧ st'.log = st.log ∧ st'.syncs = st.syncs := by
  dsimp only [fireBarrier, St.ev, St.sev] at h; split at h; · cases h
  simp only [Except.ok.injEq] at h; subst h; dsimp only at hno
  split at hno <;> split at hno; rotate_left
  any_goals (simp only [Array.size_push] at hno; omega)
  rename_i _ hB hA
  have hS : ∀ j, x.S j = ⟨st.ths[j]!, 0, #[]⟩ := fun j => by rw [hR.hS]; rfl
  have hbar : ∀ j < n, ∃ site prio fl s, st.ths[j]! = .barrier site prio fl s ∧
      site = (List.findSome? (fun j => st.ths[j]!.barSite?) (List.range st.ths.size)).getD 0 := fun j hj => by
    have hjr := List.mem_range.mpr (hR.size ▸ hj)
    have h1 := List.all_eq_true.mp hB j hjr; have h2 := List.all_eq_true.mp hA j hjr
    revert h1 h2; cases st.ths[j]! <;> simp [Yield.isBar, Yield.barSite?]
  have hfs := foldl_modify (fun _ y => barSlot next y) (List.range st.ths.size) st.ths List.nodup_range
  refine ⟨(List.findSome? (fun j => st.ths[j]!.barSite?) (List.range st.ths.size)).getD 0,
    fun j hj => let ⟨_, _, _, _, hy, hs⟩ := hbar j (List.mem_range.mp hj)
      ⟨_, by rw [hS j, hy, ← hs]; rfl⟩,
    ⟨by simpa [hR.size] using hfs.1, ?_, hR.hm, Star.refl _, footInv_start _ _ _ _⟩, rfl, rfl, rfl, rfl⟩
  funext j; simp only [XCfg.start, toS, barFire]; rw [hfs.2 j]
  by_cases hj : j < n
  · have hjs : j < st.ths.size := hR.size ▸ hj
    obtain ⟨_, _, _, _, hy, _⟩ := hbar j hj
    simp only [show j ∈ (kernel next n).ids from List.mem_range.mpr hj, ↓reduceIte,
      List.mem_range, hjs, and_self, hS j, hy]; rfl
  · have hjs : ¬ j < st.ths.size := hR.size ▸ hj
    simp only [show j ∉ (kernel next n).ids from fun h => hj (List.mem_range.mp h),
      ↓reduceIte, List.mem_range, hjs, and_false, hS j]

theorem move_cases {st st' : St σ M} {sch sch' : List Choice}
    (h : move next mem st sch = .ok (.step st' sch')) :
    (∃ c j, act next mem { st with cur := c } j = .ok st') ∨ (∃ g, fireSg next st g = .ok st') ∨
      fireRound next st = .ok st' ∨ fireBarrier next st = .ok st' ∨ st.syncs < st'.syncs :=
  (move_cases_wake next mem h).imp id <| .imp id <| .imp id <| .imp id fun hw => (wake_syncs next mem hw).2

theorem halt_of_done {y : Yield σ M} (h : y.isDone = true) (i : Nat) (acc : Array UInt8) :
    kstep next ⟨y, i, acc⟩ = .halt := by cases y <;> simp [Yield.isDone] at h; rfl

theorem xstar_pstar {K : Kernel (MTh σ M) Loc UInt8 Nat Nat CA Out Nat} {x y : Cfg σ M}
    (h : XStar K x y) : Star (PStep K) (x.S, x.m) (y.S, y.m) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih =>
    refine Star.tail ih (PStep.within ?_)
    cases hs with
    | rd hi hk => exact WStep.rd hi hk
    | wr hi hk => exact WStep.wr hi hk
    | coll h1 h2 => exact WStep.coll h1 h2

theorem loop_spec {n : Nat} (hL : Lawful mem get) : ∀ (fuel : Nat) {st st_f : St σ M} {sch : List Choice}
    {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {x : Cfg σ M},
    loop next mem fuel st sch = .ok (st_f, true) → st_f.syncs = st.syncs →
    st_f.notes.size ≤ st.notes.size → Rel next get n S0 m0 st x →
    Star (PStep (kernel next n)) (x.S, x.m) (toS st_f.ths, get st_f.mem) ∧
    (∀ j ∈ (kernel next n).ids, (kernel next n).step (toS st_f.ths j) = .halt) ∧
    (TableExcl st_f.log.toList → Run (kernel next n) S0 m0 (toS st_f.ths, get st_f.mem))
  | 0, _, _, _, _, _, _, h, _, _, _ => by simp [loop] at h
  | fuel + 1, st, st_f, sch, S0, m0, x, h, hsy, hno, hR => by
    simp only [loop] at h; split at h; · simp at h
    · rename_i st1 _ hm; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hst, hd⟩ := move_done next mem hm; subst hst; have hd := hd rfl
      have hfin : (x.S, x.m) = (toS st1.ths, get st1.mem) := by rw [hR.hS, hR.hm]
      have hall : ∀ j ∈ (kernel next n).ids, (kernel next n).step (toS st1.ths j) = .halt :=
        fun j hj => halt_of_done next (hd j (hR.size ▸ List.mem_range.mp hj)) _ _
      exact ⟨hfin ▸ Star.refl _, hall, fun hT =>
        hfin ▸ Run.last x hR.star (hR.hS ▸ hall) (raceFree_of_table hR.foot (fun _ h => h) hT)⟩
    · rename_i st' _ hm
      have e1 := move_ext next mem hm; have e2 := loop_ext next mem h
      have hsy1 : st'.syncs = st.syncs := by have := e1.2.1; have := e2.2.1; omega
      have hno1 : st'.notes.size ≤ st.notes.size := by have := e2.2.2.1; omega
      have step : ∀ {y : Cfg σ M}, XStar (kernel next n) x y → Rel next get n S0 m0 st' y →
          Star (PStep (kernel next n)) (x.S, x.m) (toS st_f.ths, get st_f.mem) ∧
          (∀ j ∈ (kernel next n).ids, (kernel next n).step (toS st_f.ths j) = .halt) ∧
          (TableExcl st_f.log.toList → Run (kernel next n) S0 m0 (toS st_f.ths, get st_f.mem)) :=
        fun hxy hR' =>
          let ih := loop_spec hL fuel h (hsy.trans hsy1.symm) (Nat.le_trans hno e1.2.2.1) hR'
          ⟨(xstar_pstar hxy).trans ih.1, ih.2.1, ih.2.2⟩
      rcases move_cases next mem hm with ⟨c, j, ha⟩ | ⟨g, hg⟩ | hr | hb | _
      · obtain ⟨_, hxy, hR', -⟩ := act_sim next mem get hL
          (⟨hR.size, hR.hS, hR.hm, hR.star, hR.foot⟩ : Rel next get n S0 m0 { st with cur := c } x) ha hsy1
        exact step hxy hR'
      · obtain ⟨_, hxy, hR', -⟩ := fireSg_sim next get hR hg hno1; exact step hxy hR'
      · obtain ⟨_, hxy, hR', -⟩ := fireSgs_sim next get hR hr hno1; exact step hxy hR'
      · obtain ⟨t, hbar, hR', -⟩ := fireBarrier_sim next get hR hb hno1
        have ih := loop_spec hL fuel h (hsy.trans hsy1.symm) (Nat.le_trans hno e1.2.2.1) hR'
        exact ⟨Star.trans (Star.tail (Star.refl _) (PStep.bar hbar)) ih.1, ih.2.1, fun hT =>
          Run.next x t hR.star hbar (raceFree_of_table hR.foot (fun _ hr => (e1.2.2.2.trans e2.2.2.2).subset hr) hT) (ih.2.2 hT)⟩
      · have := e2.2.1; omega

theorem rel_start (init : Nat → σ) (n tg : Nat) (m : M) (log : Array Row) (notes : Array Note) (syncs : Nat) :
    Rel next get n (toS (start next init n tg m log notes syncs).ths) (get m)
      (start next init n tg m log notes syncs)
      (XCfg.start (toS (start next init n tg m log notes syncs).ths) (get m)) :=
  ⟨by simp [start], rfl, rfl, Star.refl _, footInv_start _ _ _ _⟩

/-! ## Headline theorems -/

theorem loop_star {n : Nat} (hL : Lawful mem get) {init : Nat → σ} {tg : Nat} {m : M}
    {log : Array Row} {notes : Array Note} {syncs fuel : Nat} {sch : List Choice} {st : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) :
    Star (PStep (kernel next n)) (toS (start next init n tg m log notes syncs).ths, get m)
      (toS st.ths, get st.mem) ∧
    ∀ j ∈ (kernel next n).ids, (kernel next n).step (toS st.ths j) = .halt :=
  let r := loop_spec next mem get hL fuel h hsy (Nat.le_of_eq hno) (rel_start next get _ _ _ _ _ _ _)
  ⟨r.1, r.2.1⟩

theorem loop_run {n : Nat} (hL : Lawful mem get) {init : Nat → σ} {tg : Nat} {m : M}
    {log : Array Row} {notes : Array Note} {syncs fuel : Nat} {sch : List Choice} {st : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableExcl st.log.toList) :
    Run (kernel next n) (toS (start next init n tg m log notes syncs).ths) (get m)
      (toS st.ths, get st.mem) :=
  (loop_spec next mem get hL fuel h hsy (Nat.le_of_eq hno) (rel_start next get _ _ _ _ _ _ _)).2.2 hT

theorem run_unique {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → σ} {tg : Nat}
    {m : M} {log : Array Row} {notes : Array Note} {syncs fuel : Nat} {sch : List Choice} {st : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableExcl st.log.toList) :
    ∀ d, Star (PStep (kernel next n)) (toS (start next init n tg m log notes syncs).ths, get m) d →
      (∀ j ∈ (kernel next n).ids, (kernel next n).step (d.1 j) = .halt) →
      d = (toS st.ths, get st.mem) :=
  phased_det (kernel next n) (by simp [kernel]; omega) (loop_run next mem get hL h hsy hno hT)

theorem sched_indep {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → σ} {tg : Nat}
    {m : M} {log : Array Row} {notes : Array Note} {syncs fuel fuel' : Nat}
    {sch sch' : List Choice} {st st' : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableExcl st.log.toList)
    (h' : loop next mem fuel' (start next init n tg m log notes syncs) sch' = .ok (st', true))
    (hsy' : st'.syncs = syncs) (hno' : st'.notes.size = notes.size) :
    toS st'.ths = toS st.ths ∧ get st'.mem = get st.mem :=
  let ⟨hs, hh⟩ := loop_star next mem get hL h' hsy' hno'
  Prod.mk.inj (run_unique next mem get hn hL h hsy hno hT _ hs hh)

end Sim

section Eval
open AIRLean.Sem.GroupEval
variable {P M : Type} [Inhabited P] [Inhabited M] (ops : Ops P) (p : Eval.Prog) (cd : Codec) (cap : Nat)
  (mem : Mem M) (get : M → Loc → UInt8)

theorem eval_loop_run {n : Nat} (hL : Lawful mem get) {init : Nat → Th P} {tg : Nat} {m : M}
    {log : Array Row} {notes : Array Note} {syncs fuel : Nat} {sch : List Choice} {st : St (Th P) M}
    (h : loop (GroupEval.next (M := M) ops p cd cap) mem fuel
      (start (GroupEval.next (M := M) ops p cd cap) init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableExcl st.log.toList) :
    Run (kernel (GroupEval.next (M := M) ops p cd cap) n)
      (toS (start (GroupEval.next (M := M) ops p cd cap) init n tg m log notes syncs).ths) (get m)
      (toS st.ths, get st.mem) :=
  loop_run _ mem get hL h hsy hno hT

theorem eval_sched_indep {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → Th P}
    {tg : Nat} {m : M} {log : Array Row} {notes : Array Note} {syncs fuel fuel' : Nat}
    {sch sch' : List Choice} {st st' : St (Th P) M}
    (h : loop (GroupEval.next (M := M) ops p cd cap) mem fuel
      (start (GroupEval.next (M := M) ops p cd cap) init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableExcl st.log.toList)
    (h' : loop (GroupEval.next (M := M) ops p cd cap) mem fuel'
      (start (GroupEval.next (M := M) ops p cd cap) init n tg m log notes syncs) sch' = .ok (st', true))
    (hsy' : st'.syncs = syncs) (hno' : st'.notes.size = notes.size) :
    toS st'.ths = toS st.ths ∧ get st'.mem = get st.mem :=
  sched_indep _ mem get hn hL h hsy hno hT h' hsy' hno'

end Eval
end AIRLean.Sem.Group
