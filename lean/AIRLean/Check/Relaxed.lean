import AIRLean.Check.Race
import AIRLean.Check.RelaxedDefs

/-!
# Relaxed & scoped atomics: the memory model of a replayed run (`AIRLean.Check.Relaxed`)

Defines the RC11-style unscoped (`MItem`/`Hb`) and scoped (`SItem`/`ScopedHb`/`OverHb`) memory
models, proves scheduler runs are executions (`coherent`, `atomicity`), and proves relaxed /
threadgroup-scoped confirmation soundness (`hb_relaxed`, `judge_relaxed`, `scopedHb_le_overHb`,
`overHb_same_tg`, `scopedHb_same_tg`, `judgeScoped_relaxed`).
-/

namespace AIRLean.Check.Relaxed
open AIRLean.Check.Race
open AIRLean.Sem.Group (Loc)

/-! ## Scoped memory model & all-`rf` conservative over-approximation -/

inductive Scope where | threadgroup | device
  deriving DecidableEq, BEq, Repr

def Scope.includes : Scope → Nat → Nat → Bool
  | .device, _, _ => true
  | .threadgroup, g1, g2 => g1 == g2

inductive SItem where
  | acc (a : Acc) (ord : IR.Ordering) (sc : Scope)
  | fence (tg th : Nat) (ord : IR.Ordering) (sc : Scope)
  | bar (tg : Nat) (flags : Nat := 3)

def SItem.tg : SItem → Nat | .acc a _ _ => a.tg | .fence g _ _ _ => g | .bar g _ => g
def SItem.thread? : SItem → Option (Nat × Nat)
  | .acc a _ _ => some (a.tg, a.th) | .fence g j _ _ => some (g, j) | .bar _ _ => none
def SItem.erase? : SItem → Option Item
  | .acc a _ _ => some (.acc a) | .bar g fl => some (.bar g fl) | .fence .. => none

section Scoped
variable (u : Array SItem)

def SWrites (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc, u[i]? = some (.acc a o sc) ∧ a.write = true ∧ a.covers x = true

def SReads (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc, u[i]? = some (.acc a o sc) ∧ (a.write = false ∨ a.atomic = true) ∧ a.covers x = true

def ValidRf (rf : Nat → Nat → Loc → Prop) : Prop :=
  ∀ w r x, rf w r x → SWrites u w x ∧ SReads u r x

def SPo (i k : Nat) : Prop :=
  i < k ∧ ∃ p, (u[i]?.bind SItem.thread?) = some p ∧ (u[k]?.bind SItem.thread?) = some p

def ScopedRelease (p w : Nat) (sc : Scope) : Prop :=
  ∃ a o s0, u[w]? = some (.acc a o s0) ∧ a.atomic = true ∧
    ((p = w ∧ isRel o = true ∧ sc = s0) ∨
      (SPo u p w ∧ ∃ g j o', u[p]? = some (.fence g j o' sc) ∧ isRel o' = true))

def ScopedAcquire (r q : Nat) (sc : Scope) : Prop :=
  ∃ a o s0, u[r]? = some (.acc a o s0) ∧ a.atomic = true ∧
    ((q = r ∧ isAcq o = true ∧ sc = s0) ∨
      (SPo u r q ∧ ∃ g j o', u[q]? = some (.fence g j o' sc) ∧ isAcq o' = true))

def ScopedSw (rf : Nat → Nat → Loc → Prop) (p q : Nat) : Prop :=
  ∃ w r x sw sr gw gr,
    rf w r x ∧ ScopedRelease u p w sw ∧ ScopedAcquire u r q sr ∧
    (u[w]?.map SItem.tg) = some gw ∧ (u[r]?.map SItem.tg) = some gr ∧
    sw.includes gw gr = true ∧ sr.includes gw gr = true

inductive ScopedHb (rf : Nat → Nat → Loc → Prop) (space : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : SPo u i k → ScopedHb rf space i k
  | bar {i b k : Nat} {x y : SItem} {fl : Nat} : i < b → b < k → u[i]? = some x → u[k]? = some y →
      x.tg = y.tg → u[b]? = some (.bar x.tg fl) → flagsCover fl space = true → ScopedHb rf space i k
  | sw {i k : Nat} : ScopedSw u rf i k → ScopedHb rf space i k
  | trans {i j k : Nat} : ScopedHb rf space i j → ScopedHb rf space j k → ScopedHb rf space i k

def OverSw (p q : Nat) : Prop :=
  ∃ w r x sw sr gw gr,
    SWrites u w x ∧ SReads u r x ∧ ScopedRelease u p w sw ∧ ScopedAcquire u r q sr ∧
    (u[w]?.map SItem.tg) = some gw ∧ (u[r]?.map SItem.tg) = some gr ∧
    sw.includes gw gr = true ∧ sr.includes gw gr = true

inductive OverHb (space : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : SPo u i k → OverHb space i k
  | bar {i b k : Nat} {x y : SItem} {fl : Nat} : i < b → b < k → u[i]? = some x → u[k]? = some y →
      x.tg = y.tg → u[b]? = some (.bar x.tg fl) → flagsCover fl space = true → OverHb space i k
  | sw {i k : Nat} : OverSw u i k → OverHb space i k
  | trans {i j k : Nat} : OverHb space i j → OverHb space j k → OverHb space i k

def NoDevSync : Prop :=
  (∀ (i g j : Nat) (o : IR.Ordering) (sc : Scope), u[i]? = some (SItem.fence g j o sc) → sc = Scope.threadgroup) ∧
  (∀ (i : Nat) (a : Acc) (o : IR.Ordering) (sc : Scope), u[i]? = some (SItem.acc a o sc) → a.atomic = true → o ≠ .monotonic → sc = Scope.threadgroup)

def SNoFence : Prop :=
  ∀ (i g j : Nat) (o : IR.Ordering) (sc : Scope), u[i]? ≠ some (SItem.fence g j o sc)

def SRelaxedOnly : Prop :=
  ∀ (i : Nat) (a : Acc) (o : IR.Ordering) (sc : Scope), u[i]? = some (SItem.acc a o sc) → a.atomic = true → o = .monotonic

def ScopedDataRace (rf : Nat → Nat → Loc → Prop) (i k : Nat) (x : Loc) : Prop :=
  ∃ a b o o' sc sc', u[i]? = some (.acc a o sc) ∧ u[k]? = some (.acc b o' sc') ∧
    a.covers x = true ∧ b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
    atomicPairExempt a b = false ∧ ¬ ScopedHb u rf x.space i k ∧ ¬ ScopedHb u rf x.space k i

end Scoped

structure ErasesTo (u : Array SItem) (t : Array Item) (f : Nat → Nat) : Prop where
  mono : ∀ {i j : Nat}, i < j → f i < f j
  atIdx : ∀ {i : Nat} {it : Item}, t[i]? = some it → ∃ m, u[f i]? = some m ∧ m.erase? = some it
  surj : ∀ {j : Nat} {m : SItem} {it : Item}, u[j]? = some m → m.erase? = some it →
    ∃ i, f i = j ∧ t[i]? = some it

private theorem racyB_spec {t : Array Item} {i k : Nat} {x : Loc} (h : racyB t i k x = true) :
    ∃ a b, t[i]? = some (.acc a) ∧ t[k]? = some (.acc b) ∧
      a.covers x = true ∧ b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
      atomicPairExempt a b = false := by
  unfold racyB at h; split at h
  · simp only [pairConflictB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact ⟨_, _, ‹_›, ‹_›, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩
  · simp at h

section ScopedProofs
variable {u : Array SItem} {t : Array Item}

theorem scopedHb_le_overHb {rf : Nat → Nat → Loc → Prop} (hrf : ValidRf u rf) {space i k : Nat}
    (h : ScopedHb u rf space i k) : OverHb u space i k := by
  induction h with
  | po h => exact .po h
  | bar h1 h2 hx hy htg hb hfl => exact .bar h1 h2 hx hy htg hb hfl
  | sw h =>
    obtain ⟨w, r, x, sw, sr, gw, gr, hwr, hrel, hacq, hwg, hrg, hisw, hisr⟩ := h
    obtain ⟨hw, hr⟩ := hrf w r x hwr
    exact .sw ⟨w, r, x, sw, sr, gw, gr, hw, hr, hrel, hacq, hwg, hrg, hisw, hisr⟩
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem spo_same_tg {i k : Nat} (h : SPo u i k) :
    ∃ x y, u[i]? = some x ∧ u[k]? = some y ∧ x.tg = y.tg := by
  obtain ⟨_, ⟨g, j⟩, hi, hk⟩ := h
  cases hxi : u[i]? with | none => simp [hxi] at hi | some x =>
  cases hyk : u[k]? with | none => simp [hyk] at hk | some y =>
  rw [hxi] at hi; rw [hyk] at hk
  cases x <;> cases y <;> simp [SItem.thread?, SItem.tg] at hi hk ⊢
  all_goals exact hi.1.trans hk.1.symm

private theorem rel_same_tg {p w : Nat} {sc : Scope} (h : ScopedRelease u p w sc) :
    ∃ x y, u[p]? = some x ∧ u[w]? = some y ∧ x.tg = y.tg := by
  rcases h with ⟨_, _, _, hw, _, ⟨rfl, _, _⟩ | ⟨hpo, _⟩⟩
  · exact ⟨_, _, hw, hw, rfl⟩
  · exact spo_same_tg hpo

private theorem acq_same_tg {r q : Nat} {sc : Scope} (h : ScopedAcquire u r q sc) :
    ∃ x y, u[r]? = some x ∧ u[q]? = some y ∧ x.tg = y.tg := by
  rcases h with ⟨_, _, _, hr, _, ⟨rfl, _, _⟩ | ⟨hpo, _⟩⟩
  · exact ⟨_, _, hr, hr, rfl⟩
  · exact spo_same_tg hpo

private theorem rel_tg_scope (hnd : NoDevSync u) {p w : Nat} {sc : Scope}
    (h : ScopedRelease u p w sc) : sc = .threadgroup := by
  rcases h with ⟨a, o, _, hw, hat, ⟨_, hrel, rfl⟩ | ⟨_, g, j, o', hp, _⟩⟩
  · exact hnd.2 w a o sc hw hat fun hm => by simp [hm, isRel] at hrel
  · exact hnd.1 p g j o' sc hp

theorem overHb_same_tg (hnd : NoDevSync u) {space i k : Nat} (h : OverHb u space i k) :
    ∃ x y, u[i]? = some x ∧ u[k]? = some y ∧ x.tg = y.tg := by
  induction h with
  | po h => exact spo_same_tg h
  | bar _ _ hx hy htg _ _ => exact ⟨_, _, hx, hy, htg⟩
  | sw h =>
    obtain ⟨w, r, _, sw, _, gw, gr, _, _, hrel, hacq, hwg, hrg, hisw, _⟩ := h
    obtain rfl := rel_tg_scope hnd hrel
    simp only [Scope.includes, beq_iff_eq] at hisw
    obtain ⟨xp, xw, hxp, hxw, hpw⟩ := rel_same_tg hrel
    obtain ⟨xr, xq, hxr, hxq, hrq⟩ := acq_same_tg hacq
    simp only [hxw, hxr, Option.map_some, Option.some.injEq] at hwg hrg
    exact ⟨xp, xq, hxp, hxq, by rw [hpw, hwg, hisw, ← hrg, hrq]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨x, y, hx, hy, hxy⟩ := ih1; obtain ⟨y', z, hy', hz, hyz⟩ := ih2
    rw [hy] at hy'; cases hy'; exact ⟨x, z, hx, hz, hxy.trans hyz⟩

theorem scopedHb_same_tg {rf : Nat → Nat → Loc → Prop} (hrf : ValidRf u rf) (hnd : NoDevSync u)
    {space i k : Nat} (h : ScopedHb u rf space i k) :
    ∃ x y, u[i]? = some x ∧ u[k]? = some y ∧ x.tg = y.tg :=
  overHb_same_tg hnd (scopedHb_le_overHb hrf h)

private theorem serase_tg {m : SItem} {it : Item} (h : m.erase? = some it) : it.tg = m.tg := by
  cases m <;> simp [SItem.erase?] at h <;> subst h <;> rfl

private theorem ErasesTo.inj {f : Nat → Nat} (he : ErasesTo u t f) {i j : Nat}
    (h : f i = f j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | rfl | h2
  · have := he.mono h1; omega
  · rfl
  · have := he.mono h2; omega

private theorem ErasesTo.lt_of_lt {f : Nat → Nat} (he : ErasesTo u t f) {i j : Nat}
    (h : f i < f j) : i < j := by
  rcases Nat.lt_trichotomy i j with h1 | rfl | h2
  · exact h1
  · omega
  · have := he.mono h2; omega

private theorem serase_nonfence (hf : SNoFence u) {j : Nat} {m : SItem} (hm : u[j]? = some m) :
    ∃ it, m.erase? = some it := by
  cases m with | acc _ _ _ | bar _ _ => exact ⟨_, rfl⟩ | fence g th o sc => exact absurd hm (hf j g th o sc)

private theorem no_srelease (hf : SNoFence u) (hr : SRelaxedOnly u) {p w : Nat} {sc : Scope} :
    ¬ ScopedRelease u p w sc := by
  rintro ⟨a, o, s0, hw, ha, ⟨_, ho, _⟩ | ⟨_, g, j, o', hp, _⟩⟩
  · rw [hr w a o s0 hw ha] at ho; cases ho
  · exact hf p g j o' sc hp

private theorem scopedHb_relaxed_ex {rf : Nat → Nat → Loc → Prop} (hf : SNoFence u)
    (hr : SRelaxedOnly u) {f : Nat → Nat} (he : ErasesTo u t f) {space j1 j2 : Nat}
    (h : ScopedHb u rf space j1 j2) : ∃ i1 i2, f i1 = j1 ∧ f i2 = j2 ∧ HB t space i1 i2 := by
  induction h with
  | @po j1 j2 hpo =>
    obtain ⟨hj12, ⟨g, j⟩, h1, h2⟩ := hpo
    cases hm1 : u[j1]? with | none => simp [hm1] at h1 | some m1 =>
    cases hm2 : u[j2]? with | none => simp [hm2] at h2 | some m2 =>
    rw [hm1] at h1; rw [hm2] at h2
    cases m1 with
    | fence g' j' o sc => exact absurd hm1 (hf j1 g' j' o sc)
    | bar _ _ => cases h1
    | acc a o sc =>
    cases m2 with
    | fence g' j' o' sc' => exact absurd hm2 (hf j2 g' j' o' sc')
    | bar _ _ => cases h2
    | acc b o' sc' =>
    simp [SItem.thread?] at h1 h2
    obtain ⟨i1, hfi1, ht1⟩ := he.surj hm1 rfl; obtain ⟨i2, hfi2, ht2⟩ := he.surj hm2 rfl
    exact ⟨i1, i2, hfi1, hfi2, .po (he.lt_of_lt (hfi1.symm ▸ hfi2.symm ▸ hj12)) ht1 ht2
      (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)⟩
  | @bar j1 b j2 x y fl h1b hb2 hx hy hxy hb hfl =>
    obtain ⟨x', hex⟩ := serase_nonfence hf hx; obtain ⟨y', hey⟩ := serase_nonfence hf hy
    obtain ⟨i1, hfi1, ht1⟩ := he.surj hx hex; obtain ⟨i2, hfi2, ht2⟩ := he.surj hy hey
    obtain ⟨ib, hfib, htb⟩ := he.surj hb rfl
    refine ⟨i1, i2, hfi1, hfi2, .bar (he.lt_of_lt (hfi1.symm ▸ hfib.symm ▸ h1b))
      (he.lt_of_lt (hfib.symm ▸ hfi2.symm ▸ hb2)) ht1 ht2
      (by rw [serase_tg hex, serase_tg hey, hxy]) ?_⟩
    rw [htb, serase_tg hex]; simp [Item.isBarOf, hfl]
  | sw h => obtain ⟨_, _, _, _, _, _, _, _, hrel, _⟩ := h; exact absurd hrel (no_srelease hf hr)
  | trans _ _ ih1 ih2 =>
    obtain ⟨i1, im, hf1, hfm, hhb1⟩ := ih1; obtain ⟨im', i2, hfm', hf2, hhb2⟩ := ih2
    obtain rfl := he.inj (hfm.trans hfm'.symm); exact ⟨i1, i2, hf1, hf2, .trans hhb1 hhb2⟩

theorem scopedHb_relaxed {rf : Nat → Nat → Loc → Prop} (hf : SNoFence u) (hr : SRelaxedOnly u)
    {f : Nat → Nat} (he : ErasesTo u t f) {space i k : Nat} (h : ScopedHb u rf space (f i) (f k)) :
    HB t space i k := by
  obtain ⟨i1, i2, hfi1, hfi2, hhb⟩ := scopedHb_relaxed_ex hf hr he h
  obtain rfl := he.inj hfi1; obtain rfl := he.inj hfi2; exact hhb

private theorem lift_acc {f : Nat → Nat} (he : ErasesTo u t f) {j : Nat} {d : Acc}
    (hj : t[j]? = some (.acc d)) : ∃ o sc, u[f j]? = some (.acc d o sc) := by
  obtain ⟨m, hm, hme⟩ := he.atIdx hj
  cases m with
  | acc _ o sc => simp only [SItem.erase?, Option.some.injEq, Item.acc.injEq] at hme; exact ⟨o, sc, hme ▸ hm⟩
  | _ => simp [SItem.erase?] at hme

theorem judgeScoped_relaxed {orders devOrders : Nat} {whole : Bool} {c : Claim} {p : Pair}
    {rf : Nat → Nat → Loc → Prop} {f : Nat → Nat}
    (h : judgeScoped t orders devOrders whole c = .confirmed p) (hrf : ValidRf u rf)
    (hord : orders = 0 → SNoFence u ∧ SRelaxedOnly u)
    (hdev : devOrders = 0 → NoDevSync u) (he : ErasesTo u t f) :
    ScopedDataRace u rf (f p.i) (f p.k) p.x := by
  obtain ⟨hmode, hracy, _, _, _, hnik, hnki⟩ := judgeScoped_confirmed h
  obtain ⟨a, b, hi, hk, hax, hbx, hw, hat⟩ := racyB_spec hracy
  obtain ⟨o, sc, ho⟩ := lift_acc he hi; obtain ⟨o', sc', ho'⟩ := lift_acc he hk
  rcases hmode with h0 | ⟨hd0, hct⟩
  · obtain ⟨hf, hr⟩ := hord h0
    exact ⟨a, b, o, o', sc, sc', ho, ho', hax, hbx, hw, hat,
      fun h => hnik (scopedHb_relaxed hf hr he h), fun h => hnki (scopedHb_relaxed hf hr he h)⟩
  · have hnd := hdev hd0
    simp only [isCrossTg, hi, hk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hct
    refine ⟨a, b, o, o', sc, sc', ho, ho', hax, hbx, hw, hat, ?_, ?_⟩
    · intro hhb; obtain ⟨_, _, hx, hy, hxy⟩ := scopedHb_same_tg hrf hnd hhb
      rw [ho] at hx; cases hx; rw [ho'] at hy; cases hy; exact hct.1 hxy
    · intro hhb; obtain ⟨_, _, hx, hy, hxy⟩ := scopedHb_same_tg hrf hnd hhb
      rw [ho'] at hx; cases hx; rw [ho] at hy; cases hy; exact hct.1 hxy.symm

end ScopedProofs

/-! ## Unscoped RC11 model (`MItem`, specialized via `MItem.toSItem`) -/

inductive MItem where
  | acc (a : Acc) (ord : IR.Ordering)
  | fence (tg th : Nat) (ord : IR.Ordering)
  | bar (tg : Nat) (flags : Nat := 3)

def MItem.toSItem : MItem → SItem
  | .acc a o => .acc a o .device
  | .fence g j o => .fence g j o .device
  | .bar g fl => .bar g fl

def MItem.tg (m : MItem) : Nat := m.toSItem.tg
def MItem.thread? (m : MItem) : Option (Nat × Nat) := m.toSItem.thread?
def MItem.erase? (m : MItem) : Option Item := m.toSItem.erase?

section Model
variable (u : Array MItem)

def Writes (i : Nat) (x : Loc) : Prop := SWrites (u.map MItem.toSItem) i x
def Reads (i : Nat) (x : Loc) : Prop := SReads (u.map MItem.toSItem) i x
def Rf (w r : Nat) (x : Loc) : Prop :=
  w < r ∧ Writes u w x ∧ Reads u r x ∧ ∀ j, w < j → j < r → ¬ Writes u j x
def Mo (w w' : Nat) (x : Loc) : Prop := w < w' ∧ Writes u w x ∧ Writes u w' x
def Fr (r w' : Nat) (x : Loc) : Prop := r ≠ w' ∧ ∃ w, Rf u w r x ∧ Mo u w w' x
def Po (i k : Nat) : Prop := SPo (u.map MItem.toSItem) i k
def Release (p w : Nat) : Prop := ScopedRelease (u.map MItem.toSItem) p w .device
def Acquire (r q : Nat) : Prop := ScopedAcquire (u.map MItem.toSItem) r q .device
def Sw (p q : Nat) : Prop := ∃ w r x, Rf u w r x ∧ Release u p w ∧ Acquire u r q

inductive Hb (space : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → Hb space i k
  | bar {i b k : Nat} {x y : MItem} {fl : Nat} : i < b → b < k → u[i]? = some x → u[k]? = some y →
      x.tg = y.tg → u[b]? = some (.bar x.tg fl) → flagsCover fl space = true → Hb space i k
  | sw {i k : Nat} : Sw u i k → Hb space i k
  | trans {i j k : Nat} : Hb space i j → Hb space j k → Hb space i k

inductive Eco : Nat → Nat → Prop
  | rf {w r : Nat} {x : Loc} : Rf u w r x → Eco w r
  | mo {w w' : Nat} {x : Loc} : Mo u w w' x → Eco w w'
  | fr {r w : Nat} {x : Loc} : Fr u r w x → Eco r w
  | trans {i j k : Nat} : Eco i j → Eco j k → Eco i k

def DataRace (i k : Nat) (x : Loc) : Prop :=
  ∃ a b o o', u[i]? = some (.acc a o) ∧ u[k]? = some (.acc b o') ∧ a.covers x = true ∧
    b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
    atomicPairExempt a b = false ∧ ¬ Hb u x.space i k ∧ ¬ Hb u x.space k i

def NoFence : Prop := ∀ (i g j : Nat) (o : IR.Ordering), u[i]? ≠ some (MItem.fence g j o)
def RelaxedOnly : Prop :=
  ∀ (i : Nat) (a : Acc) (o : IR.Ordering), u[i]? = some (MItem.acc a o) → a.atomic = true → o = .monotonic

end Model

section Exec
variable {u : Array MItem}

theorem release_le {p w : Nat} (h : Release u p w) : p ≤ w := by
  rcases h with ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨hp, _⟩⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt hp.1

theorem acquire_le {r q : Nat} (h : Acquire u r q) : r ≤ q := by
  rcases h with ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨hp, _⟩⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt hp.1

theorem hb_fwd {space i k : Nat} (h : Hb u space i k) : i < k := by
  induction h with
  | po h => exact h.1
  | bar hib hbk => omega
  | sw h => obtain ⟨_, _, _, hrf, hrel, hacq⟩ := h; have := release_le hrel; have := acquire_le hacq; have := hrf.1; omega
  | trans _ _ ih1 ih2 => omega

theorem fr_fwd {r w' : Nat} {x : Loc} (h : Fr u r w' x) : r < w' := by
  obtain ⟨hne, w, ⟨_, _, _, hnone⟩, hww', _, hw'⟩ := h
  exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt fun hlt => hnone w' hww' hlt hw') hne

theorem eco_fwd {i k : Nat} (h : Eco u i k) : i < k := by
  induction h with | rf h => exact h.1 | mo h => exact h.1 | fr h => exact fr_fwd h | trans _ _ _ _ => omega

theorem coherent {space i k : Nat} (h : Hb u space i k) : ¬ Eco u k i ∧ i ≠ k :=
  have := hb_fwd h; ⟨fun he => by have := eco_fwd he; omega, by omega⟩

theorem atomicity {r w : Nat} {x : Loc} (hfr : Fr u r w x) (hmo : Mo u w r x) : False := by
  have := fr_fwd hfr; have := hmo.1; omega

end Exec

section Relaxed
variable {u : Array MItem} {t : Array Item}

theorem erase_tg {m : MItem} {it : Item} (h : m.erase? = some it) : it.tg = m.tg := serase_tg h

theorem erase_at (hf : NoFence u) (ht : ∀ i : Nat, t[i]? = (u[i]?).bind MItem.erase?) {i : Nat}
    {m : MItem} (hm : u[i]? = some m) : ∃ it, m.erase? = some it ∧ t[i]? = some it := by
  cases m with
  | acc _ _ | bar _ _ => exact ⟨_, rfl, by rw [ht, hm]; rfl⟩
  | fence g j o => exact absurd hm (hf i g j o)

private theorem toSItem_noFence (hf : NoFence u) : SNoFence (u.map MItem.toSItem) := fun i g j o sc hm => by
  simp only [Array.getElem?_map, Option.map_eq_some_iff] at hm
  obtain ⟨m, hm, heq⟩ := hm; cases m <;> cases heq; exact hf i g j o hm

private theorem toSItem_relaxed (hr : RelaxedOnly u) : SRelaxedOnly (u.map MItem.toSItem) := fun i a o sc hm ha => by
  simp only [Array.getElem?_map, Option.map_eq_some_iff] at hm
  obtain ⟨m, hm, heq⟩ := hm; cases m <;> cases heq; exact hr i a o hm ha

private theorem toSItem_erases (hf : NoFence u) (ht : ∀ i : Nat, t[i]? = (u[i]?).bind MItem.erase?) :
    ErasesTo (u.map MItem.toSItem) t id where
  mono h := h
  atIdx {i it} hi := by
    rw [ht] at hi; cases hm : u[i]? with
    | none => simp [hm] at hi
    | some m => exact ⟨m.toSItem, by simp [hm], by simpa [hm, MItem.erase?] using hi⟩
  surj {j m it} hm he := by
    simp only [Array.getElem?_map, Option.map_eq_some_iff] at hm
    obtain ⟨m0, hm0, rfl⟩ := hm; exact ⟨j, rfl, by rw [ht, hm0]; exact he⟩

private theorem hb_to_scopedHb {space i k : Nat} (h : Hb u space i k) :
    ScopedHb (u.map MItem.toSItem) (Rf u) space i k := by
  induction h with
  | po h => exact .po h
  | bar h1 h2 hx hy htg hb hfl =>
    exact .bar h1 h2 (by simp [hx]) (by simp [hy]) htg (by simp [hb, MItem.toSItem, MItem.tg]) hfl
  | sw h =>
    obtain ⟨w, r, x, hrf, hrel, hacq⟩ := h
    have ⟨a, o, s0, hw, _⟩ := hrel; have ⟨b, o', s1, hr', _⟩ := hacq
    exact .sw ⟨w, r, x, .device, .device, a.tg, b.tg, hrf, hrel, hacq,
      by simp [hw, SItem.tg], by simp [hr', SItem.tg], rfl, rfl⟩
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem no_release (hf : NoFence u) (hr : RelaxedOnly u) {p w : Nat} : ¬ Release u p w :=
  no_srelease (toSItem_noFence hf) (toSItem_relaxed hr)

theorem hb_relaxed (hf : NoFence u) (hr : RelaxedOnly u)
    (ht : ∀ i : Nat, t[i]? = (u[i]?).bind MItem.erase?) {space i k : Nat} (h : Hb u space i k) :
    HB t space i k :=
  scopedHb_relaxed (toSItem_noFence hf) (toSItem_relaxed hr) (toSItem_erases hf ht) (hb_to_scopedHb h)

theorem judge_relaxed {syncs : Nat} {whole : Bool} {c : Claim} {p : Pair}
    (h : judge t syncs whole c = .confirmed p) (hf : NoFence u) (hr : RelaxedOnly u)
    (ht : ∀ i : Nat, t[i]? = (u[i]?).bind MItem.erase?) : DataRace u p.i p.k p.x := by
  obtain ⟨-, hracy, -, -, -, hnik, hnki⟩ := judge_confirmed h
  obtain ⟨a, b, hi, hk, hax, hbx, hw, hat⟩ := racyB_spec hracy
  have lift : ∀ {j : Nat} {d : Acc}, t[j]? = some (.acc d) → ∃ o, u[j]? = some (.acc d o) := fun hj => by
    obtain ⟨o, _, hmap⟩ := lift_acc (toSItem_erases hf ht) hj
    simp only [Array.getElem?_map, Option.map_eq_some_iff] at hmap
    obtain ⟨m, hm, heq⟩ := hmap; cases m <;> cases heq; exact ⟨o, hm⟩
  obtain ⟨o, ho⟩ := lift hi; obtain ⟨o', ho'⟩ := lift hk
  exact ⟨a, b, o, o', ho, ho', hax, hbx, hw, hat,
    fun h => hnik (hb_relaxed hf hr ht h), fun h => hnki (hb_relaxed hf hr ht h)⟩

end Relaxed

end AIRLean.Check.Relaxed
