import AIRLean.Hazard.HazardPairsDefs
import AIRLean.Hazard.CmdOrderExact

/-!
# Candidate pair enumeration completeness (`AIRLean.HazardPairs`)

Proves `quick_ordered`, `pairs_complete`, and `hostTierW_fence` for `HazardPairsDefs`.
-/

namespace AIRLean.HazardPairs
open Std AIRLean.CmdOrder AIRLean.CmdOrder.Exact

/-! ## Specification & Oracle Invariants -/

def Dead (t : Trace) (o : Op) : Prop := ∃ c ∈ (t.cb o.cb).toList, c.commit = none

def Cand (t : Trace) (x : Obs) (a b : Op) (u : Nat) : Prop :=
  a ∈ t.ops ∧ b ∈ t.ops ∧ a.n < b.n ∧ u ∈ a.bufs ∧ u ∈ b.bufs ∧ ¬ Dead t a ∧ ¬ Dead t b ∧
    x.acc a u ∧ x.acc b u ∧ (x.w a u ∨ x.w b u) ∧ ¬ (x.r a u ∧ x.r b u) ∧
    ¬ (x.fword[a.n]? = some u ∧ x.fword[b.n]? = some u)

def E (g : Graph) (x y : Node) : Prop := y ∈ g.succ.getD x []

private theorem foldl_inv {α β : Type} (P : α → Prop) (step : α → β → α)
    (hstep : ∀ a b, P a → P (step a b)) : ∀ (l : List β) (a : α), P a → P (l.foldl step a)
  | [], _, ha => ha
  | b :: bs, _, ha => foldl_inv P step hstep bs _ (hstep _ b ha)

private theorem optMerge_cases {α : Type} {f : α → α → α} (hf : ∀ x y, f x y = x ∨ f x y = y)
    {a b : Option α} {r : α} (h : optMerge f a b = some r) : a = some r ∨ b = some r := by
  cases a with
  | none => exact Or.inr h
  | some x =>
    cases b with
    | none => exact Or.inl h
    | some y =>
      simp only [optMerge, Option.some.injEq] at h
      rcases hf x y with h' | h' <;> simp_all

private theorem insertOpt_inv {α : Type} {P : Node → α → Prop} {M : HashMap Node α}
    (hM : ∀ z v, M[z]? = some v → P z v) {x : Node} {r : Option α} (hr : ∀ v, r = some v → P x v) :
    ∀ z v, (insertOpt M x r)[z]? = some v → P z v := by
  intro z v h
  cases r with
  | none => exact hM z v h
  | some q =>
    simp only [insertOpt, HashMap.getElem?_insert] at h
    split at h
    · rename_i hxz; obtain rfl := beq_iff_eq.mp hxz; cases h; exact hr _ rfl
    · exact hM z v h

theorem hop2_plus {g : Graph} {a b : Nat} (h : hop2 g a b = true) : Plus (E g) (.enc a) (.enc b) := by
  unfold hop2 at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Plus.single (List.elem_iff.mp h)
  · obtain ⟨z, hz, hzb⟩ := List.any_eq_true.mp h
    exact Plus.tail (Plus.single hz) (List.elem_iff.mp hzb)

theorem chainOk_star {g : Graph} : ∀ {l : List Nat} {i j x y : Nat}, chainOk g l = true →
    l[i]? = some x → l[j]? = some y → i ≤ j → Star (E g) (.enc x) (.enc y)
  | [], _, _, _, _, _, hx, _, _ => by simp at hx
  | [_], i, j, _, _, _, hx, hy, _ => by cases i <;> cases j <;> simp_all; exact Star.refl _
  | _ :: _ :: _, i, j, _, _, hc, hx, hy, hij => by
    simp only [chainOk, Bool.and_eq_true] at hc
    cases i <;> cases j
    · simp_all; exact Star.refl _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      exact Star.trans (hop2_plus hc.1).star (chainOk_star hc.2 (i := 0) (by simp) (by simpa using hy) (Nat.zero_le _))
    · omega
    · exact chainOk_star hc.2 (by simpa using hx) (by simpa using hy) (by omega)

theorem star_plus {β : Type} {r : β → β → Prop} {a b c : β} (h1 : Star r a b) (h2 : Plus r b c) :
    Plus r a c := by
  induction h1 generalizing c with
  | refl => exact h2
  | tail _ hr ih => exact ih (Plus.trans (Plus.single hr) h2)

theorem minOf_mem : ∀ (l : List Nat) (m : Option Nat) (h : Nat),
    l.foldl (fun m x => some (match m with | some y => min x y | none => x)) m = some h →
      m = some h ∨ h ∈ l
  | [], _, _, hm => Or.inl hm
  | x :: l, m, h, hm => by
    rcases minOf_mem l _ h (by simpa using hm) with hm | hm
    · cases m <;> simp_all [Nat.min_def] <;> split at hm <;> simp_all
    · exact Or.inr (List.mem_cons_of_mem _ hm)

def HubOk (g : Graph) (F B : HashSet Node) : Prop :=
  ∃ r, (∀ y, F.contains y = true → Star (E g) r y) ∧ ∀ y, B.contains y = true → Star (E g) y r

def HopQ (g : Graph) (ix : Index) (x : Node) (p : Nat × Nat) : Prop :=
  ∃ y i, Star (E g) x (.enc y) ∧ ix.enc[y]? = some i ∧ i.cb = p.2 ∧ p.1 ∈ ix.host.getD p.2 []

def Oracle.Ok (g : Graph) (ix : Index) (O : Oracle) : Prop :=
  (∀ e c k : Nat, O.pos[e]? = some (c, k) →
    ∃ l : List Nat, O.chains[c]? = some l ∧ l[k]? = some e ∧ chainOk g l = true) ∧
  (∀ (x : Node) (c j : Nat), (O.lab.getD x #[]).getD c 0 = j + 1 →
    ∃ l e, O.chains[c]? = some l ∧ l[j]? = some e ∧ Plus (E g) (.enc e) x) ∧
  (∀ x p, O.hop[x]? = some p → HopQ g ix x p) ∧
  (∀ x s, O.last[x]? = some s → Plus (E g) (.step s) x) ∧
  ∀ (i : Nat) F B, O.hubs[i]? = some (F, B) → HubOk g F B

theorem Oracle.reaches_plus {g : Graph} {ix : Index} {O : Oracle} (hO : O.Ok g ix) {e1 e2 : Nat}
    (h : O.reaches (O.lab.getD (.enc e2) #[]) e1 = true) : Plus (E g) (.enc e1) (.enc e2) := by
  unfold Oracle.reaches at h
  split at h
  · rename_i c k hp
    simp only [decide_eq_true_eq] at h
    obtain ⟨l, hl, hk, hc⟩ := hO.1 _ _ _ hp
    obtain ⟨j, hj⟩ : ∃ j, (O.lab.getD (.enc e2) #[]).getD c 0 = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    obtain ⟨l', e, hl', hje, hp'⟩ := hO.2.1 _ _ _ hj
    rw [hl] at hl'; cases hl'
    exact star_plus (chainOk_star hc hk hje (by omega)) hp'
  · cases h

/-! ### Building the oracle -/

theorem amax_getD (a b : Array Nat) (i : Nat) : (amax a b).getD i 0 = max (a.getD i 0) (b.getD i 0) := by
  unfold amax; by_cases hi : i < max a.size b.size
  · simp [Array.getD, hi]
  · simp [Array.getD, hi, show ¬i < a.size by omega, show ¬i < b.size by omega]

theorem bump_getD (a : Array Nat) (c v i : Nat) :
    (bump a c v).getD i 0 = if i = c then max (a.getD i 0) v else a.getD i 0 := by
  unfold bump; by_cases hi : i < max a.size (c + 1) <;> simp [Array.getD, hi] <;> grind

def LabOk (g : Graph) (cs : Array (List Nat)) (x : Node) (a : Array Nat) : Prop :=
  ∀ c j : Nat, a.getD c 0 = j + 1 → ∃ l e, cs[c]? = some l ∧ l[j]? = some e ∧ Plus (E g) (.enc e) x

def LabInv (g : Graph) (cs : Array (List Nat)) (L : HashMap Node (Array Nat)) : Prop :=
  ∀ x, LabOk g cs x (L.getD x #[])

theorem labOk_amax {g : Graph} {cs : Array (List Nat)} {x : Node} {a b : Array Nat}
    (ha : LabOk g cs x a) (hb : LabOk g cs x b) : LabOk g cs x (amax a b) := fun c j h => by
  rw [amax_getD] at h; rcases Nat.le_total (a.getD c 0) (b.getD c 0) with hle | hle
  · exact hb c j (by omega)
  · exact ha c j (by omega)

theorem labStep_inv {g : Graph} {cs : Array (List Nat)} {pos : HashMap Nat (Nat × Nat)}
    (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x)
    (hpos : ∀ e c k : Nat, pos[e]? = some (c, k) → ∃ l : List Nat, cs[c]? = some l ∧ l[k]? = some e)
    {L : HashMap Node (Array Nat)} (hL : LabInv g cs L) (x : Node) : LabInv g cs (labStep g pos L x) := by
  have hstep : ∀ (acc : Array Nat) (y : Node), E g y x → LabOk g cs x acc → LabOk g cs x (addPred pos L acc y) := by
    intro acc y hy hacc
    have h1 : LabOk g cs x (amax acc (L.getD y #[])) := labOk_amax hacc fun c j h =>
      let ⟨l, e, hl, he, hp⟩ := hL y c j h; ⟨l, e, hl, he, Plus.tail hp hy⟩
    unfold addPred; dsimp only
    split
    · rename_i e; split
      · rename_i c k hp; intro c' j h; rw [bump_getD] at h; split at h
        · rename_i hc; subst hc
          rcases Nat.le_total ((amax acc (L.getD (.enc e) #[])).getD c' 0) (k + 1) with hle | hle
          · obtain ⟨l, hl, hk⟩ := hpos _ _ _ hp; rw [show j = k by omega]; exact ⟨l, e, hl, hk, Plus.single hy⟩
          · exact h1 c' j (by omega)
        · exact h1 c' j h
      · exact h1
    · exact h1
  have hfold : ∀ (ys : List Node) (acc : Array Nat), (∀ y ∈ ys, E g y x) → LabOk g cs x acc →
      LabOk g cs x (ys.foldl (addPred pos L) acc) := by
    intro ys; induction ys with
    | nil => exact fun _ _ h => h
    | cons y _ ih =>
      intro acc hys hacc
      exact ih _ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (hstep acc y (hys y List.mem_cons_self) hacc)
  intro z; unfold labStep; rw [HashMap.getD_insert]; split
  · obtain rfl := beq_iff_eq.mp ‹_›
    exact hfold _ _ (fun y hy => hpred _ _ hy) (fun _ _ h => by simp [Array.getD] at h)
  · exact hL z

theorem posOf_spec {cs : Array (List Nat)} {e c k : Nat} (h : (posOf cs)[e]? = some (c, k)) :
    ∃ l : List Nat, cs[c]? = some l ∧ l[k]? = some e := by
  unfold posOf at h; rw [table_get] at h
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp (lookup_mem _ _ _ h)
  obtain ⟨q, hq', he⟩ := List.mem_map.mp hq
  simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨p.1, by rw [← Array.getElem?_toList]; exact List.mem_zipIdx_iff_getElem?.mp hp,
    List.mem_zipIdx_iff_getElem?.mp hq'⟩

theorem better_cases {a b : Option (Nat × Nat)} {r : Nat × Nat} (h : better a b = some r) :
    a = some r ∨ b = some r :=
  optMerge_cases (fun _ _ => by split <;> simp) h

def HopInv (g : Graph) (ix : Index) (H : HashMap Node (Nat × Nat)) : Prop :=
  ∀ x p, H[x]? = some p → HopQ g ix x p

theorem hopStep_inv {g : Graph} {ix : Index} {H : HashMap Node (Nat × Nat)} (hH : HopInv g ix H)
    (x : Node) : HopInv g ix (hopStep g ix H x) := by
  have hfold : ∀ (ys : List Node) (acc : Option (Nat × Nat)), (∀ y ∈ ys, E g x y) →
      (∀ p, acc = some p → HopQ g ix x p) →
      ∀ p, ys.foldl (fun acc y => better acc H[y]?) acc = some p → HopQ g ix x p := by
    intro ys; induction ys with
    | nil => exact fun _ _ h => h
    | cons y _ ih =>
      intro acc hys hacc p hp
      refine ih _ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (fun q hq => ?_) p hp
      rcases better_cases hq with hq | hq
      · exact hacc q hq
      · obtain ⟨z, i, hz, hi, hc, hh⟩ := hH y q hq
        exact ⟨z, i, Star.head (hys y List.mem_cons_self) hz, hi, hc, hh⟩
  have hown : ∀ p, ownHop ix x = some p → HopQ g ix x p := by
    intro p hp; unfold ownHop at hp; split at hp
    · rename_i e; cases hi : ix.enc[e]? with
      | none => simp [hi] at hp
      | some i =>
        simp only [hi, Option.bind_some, Option.map_eq_some_iff] at hp
        obtain ⟨h, hm, rfl⟩ := hp
        exact ⟨e, i, Star.refl _, hi, rfl, (minOf_mem _ none h hm).resolve_left (by simp)⟩
    · cases hp
  exact insertOpt_inv hH (hfold _ _ (fun _ hy => hy) hown)

theorem later_cases {a b : Option Nat} {r : Nat} (h : later a b = some r) : a = some r ∨ b = some r :=
  optMerge_cases (fun x y => by simp only [Nat.max_def]; split <;> simp) h

def LastInv (g : Graph) (L : HashMap Node Nat) : Prop := ∀ x s, L[x]? = some s → Plus (E g) (.step s) x

theorem lastStep_inv {g : Graph} (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x)
    {L : HashMap Node Nat} (hL : LastInv g L) (x : Node) : LastInv g (lastStep g L x) := by
  have hfold : ∀ (ys : List Node) (acc : Option Nat), (∀ y ∈ ys, E g y x) →
      (∀ s, acc = some s → Plus (E g) (.step s) x) →
      ∀ s, ys.foldl (fun acc y => later (later acc (stepOf y)) L[y]?) acc = some s → Plus (E g) (.step s) x := by
    intro ys; induction ys with
    | nil => exact fun _ _ h => h
    | cons y _ ih =>
      intro acc hys hacc s hs
      refine ih _ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (fun q hq => ?_) s hs
      have hy := hys y List.mem_cons_self
      rcases later_cases hq with hq | hq
      · rcases later_cases hq with hq | hq
        · exact hacc q hq
        · cases y <;> cases hq; exact Plus.single hy
      · exact Plus.tail (hL y q hq) hy
  exact insertOpt_inv hL (hfold _ _ (fun _ hy => hpred _ _ hy) (fun _ h => by cases h))

theorem hubOf_ok {g : Graph} (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x) {r : Node}
    {F B : HashSet Node} (h : hubOf g r = some (F, B)) : HubOk g F B := by
  unfold hubOf at h; split at h
  · rename_i F' B' hF hB; cases h
    refine ⟨r, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨z, hz, hzy⟩ := reach_sub _ hF y hy; rw [List.mem_singleton.mp hz] at hzy; exact hzy
    · obtain ⟨z, hz, hzy⟩ := reach_sub _ hB y hy; rw [List.mem_singleton.mp hz] at hzy
      exact Star.flip (Star.mono (fun a b h => hpred a b h) hzy)
  · cases h

theorem oracle_ok (g : Graph) (ix : Index) (encs : List Nat)
    (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x) : (oracle g ix encs).Ok g ix := by
  unfold oracle; dsimp only
  generalize hcs : (((greedy g encs).qsort (fun a b => b.length < a.length)).toList.take maxChains).filter
    (chainOk g) = L
  have hok : ∀ l ∈ L, chainOk g l = true := fun l hl => (List.mem_filter.mp (hcs ▸ hl)).2
  have hpos := fun e c k (h : (posOf L.toArray)[e]? = some (c, k)) => posOf_spec h
  refine ⟨fun e c k h => ?_, ?_, ?_, ?_, fun i F B h => ?_⟩
  · obtain ⟨l, hl, hk⟩ := hpos e c k h
    exact ⟨l, hl, hk, hok l (by rw [← Array.getElem?_toList] at hl; simpa using List.mem_of_getElem? hl)⟩
  · exact foldl_inv (LabInv g L.toArray) (labStep g (posOf L.toArray)) (fun _ x h => labStep_inv hpred hpos h x) _ _
      (foldl_inv (LabInv g L.toArray) (labStep g (posOf L.toArray)) (fun _ x h => labStep_inv hpred hpos h x) _ _
        fun _ _ _ h => by simp [Array.getD] at h)
  · exact foldl_inv (HopInv g ix) (hopStep g ix) (fun _ x h => hopStep_inv h x) _ _
      (foldl_inv (HopInv g ix) (hopStep g ix) (fun _ x h => hopStep_inv h x) _ _ fun _ _ h => by simp at h)
  · exact foldl_inv (LastInv g) (lastStep g) (fun _ x h => lastStep_inv hpred h x) _ _
      (foldl_inv (LastInv g) (lastStep g) (fun _ x h => lastStep_inv hpred h x) _ _ fun _ _ h => by simp at h)
  · simp only [List.getElem?_toArray] at h
    have hm := List.mem_of_getElem? h; unfold hubsOf at hm
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm
    split at hp <;> first | exact hubOf_ok hpred hp | cases hp

/-! ## The cheap orderings -/

section QuickProof
variable (t : Trace) (mw : Op → Nat → Bool) (x : Obs)

theorem minAbove_spec {l : List Nat} {n h : Nat} (hm : minOf (l.filter (n < ·)) = some h) :
    h ∈ l ∧ n < h := by
  rcases minOf_mem _ none h hm with hm | hm
  · cases hm
  · simpa using List.mem_filter.mp hm

private theorem mem_scopeBars {p : Barrier → Bool} {e n : Nat} (h : n ∈ (scopeBars t p).getD e []) :
    ∃ br ∈ t.barriers, br.enc = e ∧ br.m4 = false ∧ p br = true ∧ br.n = n := by
  obtain ⟨br, hbr, he⟩ := List.mem_map.mp (mem_group.mp h)
  simp only [Prod.mk.injEq] at he
  obtain ⟨hbr1, hbr2⟩ := List.mem_filter.mp hbr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbr2
  exact ⟨br, hbr1, he.1, hbr2.1, hbr2.2, he.2⟩

theorem mem_resBars {e u n : Nat} (h : n ∈ (resBars t).getD (e, u) []) :
    ∃ br ∈ t.barriers, br.enc = e ∧ br.m4 = false ∧ u ∈ br.res ∧ br.n = n := by
  obtain ⟨br, hbr, hm⟩ := List.mem_flatMap.mp (mem_group.mp h)
  obtain ⟨hbr1, hbr2⟩ := List.mem_filter.mp hbr
  obtain ⟨u', hu', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he; obtain ⟨⟨hbe, rfl⟩, hbn⟩ := he
  exact ⟨br, hbr1, hbe, by simpa using hbr2, hu', hbn⟩

theorem E_ge (hwf : wfB t = true) (hok : trackedOk t (index t) = true) {y z : Node}
    (h : E (graph t mw (index t) true) y z) : GE t mw true y z :=
  edge_ge t mw hwf hok (succ_ge t mw h)

theorem pred_E {g : Graph} (hg : g = graph t mw (index t) true) :
    ∀ x y, y ∈ g.pred.getD x [] → E g y x := fun _ _ h => by
  subst hg; exact mem_group.mpr (pred_ge t mw h)

/-- **Each cheap condition is a real ordering**: `quick` says "ordered" only when `verdict` does. -/
theorem quick_ordered (hwf : wfB t = true) (hok : trackedOk t (index t) = true) {O : Oracle}
    (hO : O.Ok (graph t mw (index t) true) (index t)) {a b : Op} {u : Nat}
    (h : quick t O (resBars t) (mkUse t (index t) O x (bufBars t) (texBars t) (callsBy t) a u)
      (mkUse t (index t) O x (bufBars t) (texBars t) (callsBy t) b u) u = true) :
    verdict t mw a b u = .ordered := by
  suffices hc : FwdOrd t mw (Star (GE t mw true)) a b u by
    unfold verdict verdictR; split <;> first | rfl | exact absurd (Or.inl hc) ‹_›
  have hplus : ∀ {x' y' : Node}, Plus (E (graph t mw (index t) true)) x' y' →
      Plus (GE t mw true) x' y' := fun hp => Plus.bind (fun _ _ h => Plus.single (E_ge t mw hwf hok h)) hp
  unfold quick at h; split at h
  · rename_i he; have he : a.enc = b.enc := beq_iff_eq.mp he
    refine Or.inl ⟨he, fun i hi => ?_⟩
    unfold intra mkUse at h; simp only [index_enc] at h
    rw [show t.enc a.enc = some i by simpa using hi] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true,
      List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | ⟨hc, hn⟩) | ⟨n, hn, hlt⟩) | ⟨n, hn, hlt⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨hc, fun ⟨c, hm, hce, hlo, hhi⟩ => ?_⟩)
      have := List.any_eq_false.mp hn _ (mem_group.mpr (List.mem_map.mpr ⟨c, hm, by rw [hce]⟩))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this ⟨hlo, hhi⟩
    · obtain ⟨hn1, hn2⟩ := minAbove_spec hn
      cases ht : t.isTex u <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at hn1
      · obtain ⟨br, hbr, hbe, hm4, hbb, rfl⟩ := mem_scopeBars t hn1
        exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe, hn2, hlt, hm4, Or.inl (by simp [Barrier.coversScope, ht, hbb])⟩))
      · obtain ⟨br, hbr, hbe, hm4, hbt, rfl⟩ := mem_scopeBars t hn1
        exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe, hn2, hlt, hm4, Or.inl (by simp [Barrier.coversScope, ht, hbt])⟩))
    · obtain ⟨br, hbr, hbe, hm4, hbu, rfl⟩ := mem_resBars t hn
      exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe, hlt.1, hlt.2, hm4, Or.inr hbu⟩))
  · rename_i hne; have hne : a.enc ≠ b.enc := by simpa [mkUse] using hne
    refine Or.inr ⟨hne, ?_⟩
    have hhop : ∀ {h0 c : Nat}, O.hop[Node.enc a.enc]? = some (h0, c) → c ≠ b.cb →
        (∃ y ∈ t.encs.map (·.1), Star (GE t mw true) (.enc a.enc) (.enc y) ∧
          ∃ i ∈ (t.enc y).toList, i.cb ≠ b.cb ∧ h0 ∈ hostTimes t i.cb) := by
      intro h0 c hh hneCb
      obtain ⟨y, i, hy, hi, hc, hm⟩ := hO.2.2.1 _ _ hh; rw [index_enc] at hi
      exact ⟨y, List.mem_map.mpr ⟨(y, i), lookup_mem _ _ _ hi, rfl⟩,
        Star.mono (fun _ _ h => E_ge t mw hwf hok h) hy, i, by simp [hi], by rw [hc]; exact hneCb,
        index_host_sub t hwf (by rw [hc]; exact hm)⟩
    simp only [Bool.or_eq_true] at h
    rcases h with ((((h | h) | h) | h) | h)
    · left; unfold short mkUse at h
      simp only [index_cb, index_enc, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨hu, hca⟩, hea⟩, hcb⟩, heb⟩, hord⟩ := h
      refine ⟨hu, by simp [isMtl4, hca, hea], by simp [isMtl4, hcb, heb], ?_⟩
      rcases hord with h | h
      · exact Or.inl h
      · split at h
        · rename_i ca cb hca' hcb'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
          exact Or.inr ⟨ca, by simp [hca'], cb, by simp [hcb'], h.1, h.2⟩
        · cases h
    · right; left; left
      obtain ⟨z, hz, hzb⟩ := (hplus (Oracle.reaches_plus hO h)).head_star
      exact ⟨z, target_mem t mw hz, hz, hzb⟩
    · right; left; left
      obtain ⟨i, hia, hib⟩ := List.any_eq_true.mp h
      unfold mkUse at hia hib
      simp only [List.mem_filter, List.mem_range, List.elem_iff] at hia hib
      cases hi : O.hubs[i]? with
      | none => simp [hi] at hia
      | some p =>
        rw [hi] at hia hib
        obtain ⟨r, hF, hB⟩ := hO.2.2.2.2 i p.1 p.2 hi
        have hs := Star.trans (hB _ (by simpa using hia.2)) (hF _ (by simpa using hib.2))
        obtain ⟨z, hz, hzb⟩ := (hplus (Star.plus hs (by simpa using hne))).head_star
        exact ⟨z, target_mem t mw hz, hz, hzb⟩
    · right; left; right; unfold hopBefore mkUse at h; simp only [index_cb] at h
      split at h
      · rename_i h0 c k hh hk
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
        obtain ⟨y, hy1, hy2, i, hi, hcbne, hd⟩ := hhop hh h.1
        cases hcb : t.cb b.cb with
        | none => simp [hcb] at hk
        | some cb =>
          rw [hcb] at hk
          exact ⟨y, hy1, hy2, i, hi, hcbne, h0, hd, Or.inl ⟨cb, by simp [hcb], k, by simpa using hk, h.2⟩⟩
      · cases h
    · right; left; right; unfold hopBefore mkUse at h
      split at h
      · rename_i h0 c s0 hh hs
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
        obtain ⟨y, hy1, hy2, i, hi, hcbne, hd⟩ := hhop hh h.1
        have hp := hplus (hO.2.2.2.1 _ _ hs); obtain ⟨z, hz, _⟩ := hp.head_star
        exact ⟨y, hy1, hy2, i, hi, hcbne, h0, hd, Or.inr ⟨s0, step_mem_steps t (source_mem t mw hz), h.2, hp.star⟩⟩
      · cases h

end QuickProof

/-! ## Completeness -/

theorem isOrdered_iff (r : Except String Verdict) : isOrdered r = true ↔ r = .ok .ordered := by
  unfold isOrdered; split <;> simp_all

section Complete
variable (k : Ctx)

def Grows (st st' : St) : Prop := (∀ o ∈ st.out, o ∈ st'.out) ∧ st.n ≤ st'.n

theorem grows_refl (st : St) : Grows st st := ⟨fun _ h => h, Nat.le_refl _⟩

theorem grows_trans {a b c : St} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨fun o h => h2.1 o (h1.1 o h), Nat.le_trans h1.2 h2.2⟩

theorem add_grows (st : St) (o : Out) : Grows st (st.add k o) :=
  ⟨fun _ h => by unfold St.add; dsimp only; split <;> first | exact List.mem_cons_of_mem _ h | exact h,
   by simp [St.add]⟩

theorem check_cache_ok (a b : Use) (u : Nat) (st : St) (hc : st.cache.Ok k.gt k.gf) :
    (check k a b u st).cache.Ok k.gt k.gf := by
  unfold check
  split
  · split; · exact hc
    split; · exact hc
    split
    · dsimp only; split <;> exact (verdictFastCached_eq k.t k.ix k.gt k.gf hc a.o b.o u).2
    · exact hc
  · exact hc

theorem check2_cache_ok (p q : Use) (u : Nat) (st : St) (hc : st.cache.Ok k.gt k.gf) :
    (check2 k p q u st).cache.Ok k.gt k.gf := by
  unfold check2; split <;> exact check_cache_ok k _ _ u st hc

theorem emitFor_cache_ok (u : Nat) (p : Use) : ∀ (qs : List Use) (st : St),
    st.cache.Ok k.gt k.gf → (emitFor k u p qs st).cache.Ok k.gt k.gf
  | [], _, hc => hc
  | q :: qs, st, hc => emitFor_cache_ok u p qs _ (check2_cache_ok k p q u st hc)

theorem pairsGo_cache_ok (u : Nat) : ∀ (l : List Use) (st : St),
    st.cache.Ok k.gt k.gf → (pairsGo k u l st).cache.Ok k.gt k.gf
  | [], _, hc => hc
  | p :: rest, st, hc => pairsGo_cache_ok u rest _ (emitFor_cache_ok k u p rest st hc)

theorem check_grows (a b : Use) (u : Nat) (st : St) : Grows st (check k a b u st) := by
  unfold check
  repeat' (split; try exact grows_refl _; try exact add_grows k _ _)
  all_goals first | exact grows_refl _ | exact add_grows k _ _ |
    exact add_grows k { st with cache := (verdictFastCached k.t k.ix k.gt k.gf st.cache a.o b.o u).2 } _

theorem check2_grows (p q : Use) (u : Nat) (st : St) : Grows st (check2 k p q u st) := by
  unfold check2; split <;> exact check_grows k _ _ u st

theorem emitFor_grows (u : Nat) (p : Use) : ∀ (qs : List Use) (st : St), Grows st (emitFor k u p qs st)
  | [], st => grows_refl st
  | q :: qs, st => grows_trans (check2_grows k p q u st) (emitFor_grows u p qs _)

theorem pairsGo_grows (u : Nat) : ∀ (l : List Use) (st : St), Grows st (pairsGo k u l st)
  | [], st => grows_refl st
  | p :: rest, st => grows_trans (emitFor_grows k u p rest st) (pairsGo_grows u rest _)

theorem fold_grows : ∀ (gs : List (Nat × List Use)) (st : St),
    Grows st (gs.foldl (fun st p => pairsGo k p.1 p.2 st) st)
  | [], st => grows_refl st
  | _ :: gs, _ => grows_trans (pairsGo_grows k _ _ _) (fold_grows gs _)

def Sees (a b u : Nat) (st : St) : Prop :=
  (∃ r, r ≠ .ok .ordered ∧ (a, b, u, r) ∈ st.out) ∨ k.cap ≤ st.n

theorem sees_grows {a b u : Nat} {st st' : St} (h : Sees k a b u st) (hg : Grows st st') :
    Sees k a b u st' :=
  h.imp (fun ⟨r, hr, h⟩ => ⟨r, hr, hg.1 _ h⟩) (fun h => Nat.le_trans h hg.2)

theorem add_sees {a b u : Nat} {r : Except String Verdict} (hr : r ≠ .ok .ordered) (st : St) :
    Sees k a b u (st.add k (a, b, u, r)) := by
  unfold St.add Sees; dsimp only; split
  · exact Or.inl ⟨r, hr, List.mem_cons_self⟩
  · exact Or.inr (by omega)

theorem emitFor_sees (u : Nat) (p q : Use) {a b : Nat}
    (hq : ∀ st, st.cache.Ok k.gt k.gf → Sees k a b u (check2 k p q u st)) :
    ∀ (qs : List Use) (st : St), st.cache.Ok k.gt k.gf → q ∈ qs → Sees k a b u (emitFor k u p qs st)
  | [], _, _, h => absurd h List.not_mem_nil
  | q' :: qs, st, hc, h => by
    unfold emitFor
    rcases List.mem_cons.mp h with rfl | h
    · exact sees_grows k (hq st hc) (emitFor_grows k u p qs _)
    · exact emitFor_sees u p q hq qs _ (check2_cache_ok k p q' u st hc) h

theorem pairsGo_sees (u : Nat) {a b : Use} (hab : a.o.n < b.o.n)
    (hr : ∀ st, st.cache.Ok k.gt k.gf → Sees k a.o.n b.o.n u (check k a b u st)) :
    ∀ (l : List Use) (st : St), st.cache.Ok k.gt k.gf → a ∈ l → b ∈ l → Sees k a.o.n b.o.n u (pairsGo k u l st)
  | [], _, _, ha, _ => absurd ha List.not_mem_nil
  | p :: rest, st, hc, ha, hb => by
    unfold pairsGo
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · omega
    · exact sees_grows k (emitFor_sees k u a b (fun st hst => by unfold check2; rw [ite_eq_left hab]; exact hr st hst) rest st hc hb') (pairsGo_grows k u rest _)
    · exact sees_grows k (emitFor_sees k u b a (fun st hst => by unfold check2; rw [ite_eq_right (by omega)]; exact hr st hst) rest st hc ha') (pairsGo_grows k u rest _)
    · exact pairsGo_sees u hab hr rest _ (emitFor_cache_ok k u p rest st hc) ha' hb'

theorem fold_sees {a b u : Nat} {l : List Use}
    (h : ∀ st, st.cache.Ok k.gt k.gf → Sees k a b u (pairsGo k u l st)) :
    ∀ (gs : List (Nat × List Use)) (st : St), st.cache.Ok k.gt k.gf → (u, l) ∈ gs →
      Sees k a b u (gs.foldl (fun st p => pairsGo k p.1 p.2 st) st)
  | [], _, _, hm => absurd hm List.not_mem_nil
  | g :: gs, st, hc, hm => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact sees_grows k (h st hc) (fold_grows k gs _)
    · exact fold_sees h gs _ (pairsGo_cache_ok k g.1 g.2 st hc) hm

end Complete

section Main
variable (t : Trace) (mw : Op → Nat → Bool) (x : Obs) (cap budget : Nat)

theorem ctx_ok : (oracle (graph t mw (index t) true) (index t) (encOrder t)).Ok
    (graph t mw (index t) true) (index t) :=
  oracle_ok _ _ _ (pred_E t mw rfl)

theorem check_sees {a b : Op} {u : Nat} (hc : Cand t x a b u) (hv : verdict t mw a b u ≠ .ordered)
    (st : St) (hcache : st.cache.Ok (ctx t mw cap budget).gt (ctx t mw cap budget).gf) :
    Sees (ctx t mw cap budget) a.n b.n u (check (ctx t mw cap budget)
      (mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) a u)
      (mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) b u) u st) := by
  obtain ⟨_, _, hab, _, _, _, _, _, _, hw, hr, hfw⟩ := hc
  unfold check
  rw [ite_eq_left]
  rotate_left
  · simp only [mkUse, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨decide_eq_true hab, hw⟩, by grind⟩, by grind⟩
  split
  · exact add_sees _ (by simp) st
  · rename_i htr
    have htr : trust t = true := by simpa [ctx] using htr
    have ⟨hwf, hok⟩ : wfB t = true ∧ trackedOk t (index t) = true := by
      unfold trust at htr; simp only [Bool.and_eq_true] at htr; exact htr.1
    split
    · exact absurd (quick_ordered t mw x hwf hok (ctx_ok t mw) ‹_›) hv
    · split
      · dsimp only
        have hveq := (verdictFastCached_eq t (index t) (graph t mw (index t) true)
          (graph t mw (index t) false) hcache a b u).1
        split
        · rename_i hf; dsimp only [ctx, mkUse] at hf; rw [hveq] at hf
          exact absurd (verdictFast_ordered t mw hwf hok ((isOrdered_iff _).mp hf)) hv
        · rename_i hf
          exact sees_grows _ (add_sees _ (fun h => hf ((isOrdered_iff _).mpr h))
            { st with cache := (verdictFastCached t (index t) (ctx t mw cap budget).gt
              (ctx t mw cap budget).gf st.cache a b u).2 }) (grows_refl _)
      · exact add_sees _ (by simp) st

/-- **Every candidate pair that `verdict` does not order is reported**, unless `cap` is reached. -/
theorem pairs_complete {a b : Op} {u : Nat} (hc : Cand t x a b u) (hv : verdict t mw a b u ≠ .ordered) :
    (∃ r, r ≠ .ok .ordered ∧ (a.n, b.n, u, r) ∈ (pairs t mw x cap budget).out) ∨
      cap ≤ (pairs t mw x cap budget).n := by
  have huse : ∀ o, o ∈ t.ops → ¬ Dead t o → u ∈ o.bufs → x.acc o u = true →
      (u, mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) o u) ∈ uses t x (ctx t mw cap budget).O := by
    intro o ho hd hu hm; unfold uses
    refine List.mem_flatMap.mpr ⟨o, ho, ?_⟩
    rw [ite_eq_right]
    · exact List.mem_filterMap.mpr ⟨u, hu, by rw [ite_eq_right (by simpa using hm)]⟩
    · rw [index_cb]; intro h; cases hcb : t.cb o.cb with
      | none => rw [hcb] at h; simp at h
      | some c => exact hd ⟨c, by simp [hcb], by rw [hcb] at h; simpa using h⟩
  have ⟨ha, hb, hab, hua, hub, hda, hdb, hma, hmb, _, _, _⟩ := hc
  let L := uses t x (ctx t mw cap budget).O
  have hA := mem_group.mpr (huse a ha hda hua hma)
  have hB := mem_group.mpr (huse b hb hdb hub hmb)
  have hsome : (group L)[u]? = some ((group L).getD u []) := by
    rw [HashMap.getD_eq_getD_getElem?] at hA ⊢
    cases h : (group L)[u]? with | none => rw [h] at hA; simp at hA | some _ => rfl
  have hP : ∀ st, st.cache.Ok (ctx t mw cap budget).gt (ctx t mw cap budget).gf →
      Sees (ctx t mw cap budget) a.n b.n u (pairsGo (ctx t mw cap budget) u ((group L).getD u []) st) := fun st hst =>
    pairsGo_sees _ u (a := mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) a u)
      (b := mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) b u) hab
      (fun st hst => check_sees t mw x cap budget hc hv st hst) _ st hst hA hB
  exact fold_sees _ hP _ _ (ReachCache.empty_ok _ _) (HashMap.mem_toList_iff_getElem?_eq_some.mpr hsome)

end Main

/-! ## Host-race fence-word skip -/

theorem hostTierW_fence {t : Trace} {cx : HazardRules.Ctx} {x : Obs} {uid : Nat}
    {tr : HazardRules.Trap} (h : x.fword[tr.op.n]? = some uid) : hostTierW t cx x uid tr = .none := by
  simp [hostTierW, h]

theorem hostTierW_other {t : Trace} {cx : HazardRules.Ctx} {x : Obs} {uid : Nat}
    {tr : HazardRules.Trap} (h : x.fword[tr.op.n]? ≠ some uid) :
    hostTierW t cx x uid tr = HazardRules.hostTier t cx tr := by
  simp [hostTierW, h]

end AIRLean.HazardPairs
