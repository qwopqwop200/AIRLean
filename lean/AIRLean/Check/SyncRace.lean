import AIRLean.Check.SyncRaceDefs
import AIRLean.Check.Relaxed
import AIRLean.IR.ProofUtil

/-!
# Fence and ordered-atomic happens-before race judge (`AIRLean.Check.SyncRace`)

Defines the scoped, space-aware memory model (`SyncHb`, `OverHb`, `SyncDataRace`) with fences,
ordered atomics, release sequences (RMW + `po-loc`), participating threadgroup barriers, and
lane-masked SIMD-group memory barriers, and proves all-`rf` soundness (`syncHb_le_overHb`,
`checkCutB_sound`, `judgeSync_confirmed`, `judgeSync_sound`).
-/

namespace AIRLean.Check.SyncRace
open AIRLean.Check.Race (Acc Pair Claim flagsCover)
open AIRLean.Check.Relaxed (isRel isAcq)
open AIRLean.Sem.Group (Loc SIMD)
open AIRLean.IR.ProofUtil

private theorem hs_insert_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a : α) : (s.insert a).contains a = true := by simp [Std.HashSet.contains_insert]

private theorem hs_insert_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {a b : α} (h : s.contains b = true) : (s.insert a).contains b = true := by
  simp [Std.HashSet.contains_insert, h]

private theorem hsInsertIf_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {c : Bool} {a b : α} (h : s.contains b = true) :
    (hsInsertIf s c a).contains b = true := by unfold hsInsertIf; split <;> first | exact hs_insert_mono h | exact h

private theorem hsInsertIf_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {c : Bool} {a : α} (hc : c = true) :
    (hsInsertIf s c a).contains a = true := by simp [hsInsertIf, hc]

private theorem insertPartBy_fold_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (ps : Array Bool) (f : Nat → α) (k : α) (l : List Nat) (acc : Std.HashSet α)
    (h : acc.contains k = true) :
    (l.foldl (fun a th => if ps.getD th false then a.insert (f th) else a) acc).contains k = true :=
  foldl_inv (P := fun (a : Std.HashSet α) => a.contains k = true) h fun _ _ _ ha => by
    split <;> first | exact hs_insert_mono ha | exact ha

private theorem insertPartBy_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {ps : Array Bool} {f : Nat → α} {k : α} (h : s.contains k = true) :
    (insertPartBy s ps f).contains k = true :=
  insertPartBy_fold_mono ps f k (List.range ps.size) s h

private theorem insertPartBy_mem {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : Std.HashSet α) {ps : Array Bool} (f : Nat → α) {th : Nat} (h : ps.getD th false = true) :
    (insertPartBy s ps f).contains (f th) = true := by
  have go : ∀ (l : List Nat) (acc : Std.HashSet α), th ∈ l →
      (l.foldl (fun a t => if ps.getD t false then a.insert (f t) else a) acc).contains (f th) = true := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons t rest ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · rw [ite_eq_left h]; exact insertPartBy_fold_mono ps f (f th) rest _ (hs_insert_self acc (f th))
      · exact ih _ hrest
  exact go (List.range ps.size) s (List.mem_range.mpr (array_getD_true_lt h))

private theorem laneBit_toBitVec (th : Nat) : (laneBit th).toBitVec = (1#32) <<< (th % SIMD) := by
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  change (1#32 : BitVec 32) <<< ((BitVec.ofNat 32 (th % SIMD)).toNat % 32) = (1#32) <<< (th % SIMD)
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : th % SIMD < 2 ^ 32), Nat.mod_eq_of_lt hlt]

private theorem laneInMask_iff_getLsbD (mask : UInt32) (th : Nat) :
    laneInMask mask th = true ↔ mask.toBitVec.getLsbD (th % SIMD) = true := by
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  unfold laneInMask
  simp only [bne_iff_ne, ne_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and, laneBit_toBitVec, UInt32.toBitVec_ofNat]
  constructor
  · intro hne
    cases h0 : mask.toBitVec.getLsbD (th % SIMD) with
    | true => rfl
    | false =>
      exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.zero_testBit]
      by_cases heq : i = th % SIMD
      · subst heq; simp [h0]
      · by_cases hge : th % SIMD ≤ i
        · cases hd : i - th % SIMD with
          | zero => omega
          | succ _ => simp [Nat.testBit_succ]
        · simp [show ¬ th % SIMD ≤ i by omega]
  · intro ht heq
    have hget := congrArg (fun bv => bv.getLsbD (th % SIMD)) heq
    simp [hlt, BitVec.getLsbD_eq_getElem hlt] at hget ht; simp [ht] at hget

private theorem laneInMask_self (th : Nat) : laneInMask (laneBit th) th = true := by
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  rw [laneInMask_iff_getLsbD, laneBit_toBitVec]; simp [hlt]

private theorem laneInMask_or_left {a b : UInt32} {th : Nat} (h : laneInMask a th = true) :
    laneInMask (a ||| b) th = true := by
  rw [laneInMask_iff_getLsbD] at h ⊢; simp [UInt32.toBitVec_or, BitVec.getLsbD_or, h]

private theorem laneInMask_or_right {a b : UInt32} {th : Nat} (h : laneInMask b th = true) :
    laneInMask (a ||| b) th = true := by
  rw [laneInMask_iff_getLsbD] at h ⊢; simp [UInt32.toBitVec_or, BitVec.getLsbD_or, h]

private theorem and_ne_zero_of_laneInMask {a b : UInt32} {th : Nat}
    (ha : laneInMask a th = true) (hb : laneInMask b th = true) : ((a &&& b) != 0) = true := by
  rw [laneInMask_iff_getLsbD] at ha hb
  simp only [bne_iff_ne, ne_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and, UInt32.toBitVec_ofNat]
  intro heq; have hget := congrArg (fun bv => bv.getLsbD (th % SIMD)) heq
  simp [BitVec.getLsbD_and, ha, hb] at hget

private theorem hmOr32_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {k k' : α} {v : UInt32} {th : Nat}
    (h : laneInMask (m.getD k' 0) th = true) : laneInMask ((hmOr32 m k v).getD k' 0) th = true := by
  unfold hmOr32; split; · exact h
  rw [Std.HashMap.getD_insert]; split
  · rename_i heq
    have hsame : m.getD k 0 = m.getD k' 0 := by
      simpa [Std.HashMap.getD_eq_getD_getElem?] using congrArg (Option.getD · 0) (Std.HashMap.getElem?_congr heq)
    exact hsame ▸ laneInMask_or_left h
  · exact h

private theorem hmOr32_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {k : α} {v : UInt32} {th : Nat} (hv : laneInMask v th = true) :
    laneInMask ((hmOr32 m k v).getD k 0) th = true := by
  have hnz : (v == 0) = false := by
    cases h : (v == 0); · rfl
    · have : v = 0 := by simpa using h
      subst this; rw [laneInMask_iff_getLsbD] at hv; simp at hv
  simp only [hmOr32, hnz, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getD_insert_self]
  exact laneInMask_or_right hv

private theorem hmOr32If_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {c : Bool} {k k' : α} {v : UInt32} {th : Nat}
    (h : laneInMask (m.getD k' 0) th = true) : laneInMask ((hmOr32If m c k v).getD k' 0) th = true := by
  unfold hmOr32If; split
  · exact hmOr32_mono h
  · exact h

private theorem hmOr32If_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {c : Bool} {k : α} {v : UInt32} {th : Nat}
    (hc : c = true) (hv : laneInMask v th = true) :
    laneInMask ((hmOr32If m c k v).getD k 0) th = true := by
  simp only [hmOr32If, hc, ↓reduceIte]; exact hmOr32_self hv

/-! ## Scoped, space-aware memory model with fences, ordered atomics, and release sequences -/

section Model
variable (u : Array SyncItem)

def Writes (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc rmw, u[i]? = some (.acc a o sc rmw) ∧ a.write = true ∧ a.covers x = true

def Reads (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc rmw, u[i]? = some (.acc a o sc rmw) ∧ (a.write = false ∨ a.atomic = true) ∧ a.covers x = true

def WritesFp (i : Nat) (fp : Fp) : Prop :=
  ∃ a o sc rmw, u[i]? = some (.acc a o sc rmw) ∧ a.write = true ∧ a.loc = fp.1 ∧ a.size = fp.2

def ReadsFp (i : Nat) (fp : Fp) : Prop :=
  ∃ a o sc rmw, u[i]? = some (.acc a o sc rmw) ∧ (a.write = false ∨ a.atomic = true) ∧ a.loc = fp.1 ∧ a.size = fp.2

def IsRmwAt (w : Nat) (fp : Fp) (sc : SyncScope) : Prop :=
  ∃ a o, u[w]? = some (.acc a o sc true) ∧ a.atomic = true ∧ a.write = true ∧ a.loc = fp.1 ∧ a.size = fp.2

def IsAtomicWriteAt (w : Nat) (fp : Fp) (sc : SyncScope) : Prop :=
  ∃ a o rmw, u[w]? = some (.acc a o sc rmw) ∧ a.atomic = true ∧ a.write = true ∧ a.loc = fp.1 ∧ a.size = fp.2

def ValidRf (rf : Nat → Nat → Loc → Prop) : Prop :=
  ∀ w r x, rf w r x → Writes u w x ∧ Reads u r x

def Po (i k : Nat) : Prop :=
  i < k ∧ ∃ p, (u[i]?.bind SyncItem.thread?) = some p ∧ (u[k]?.bind SyncItem.thread?) = some p

def BarOrd (sp : Nat) (i k : Nat) : Prop :=
  ∃ b x y fl part, i < b ∧ b < k ∧ u[i]? = some x ∧ u[k]? = some y ∧
    x.tg = y.tg ∧ u[b]? = some (.bar x.tg fl part) ∧ flagsCover fl sp = true ∧
    partAllows part x = true ∧ partAllows part y = true

def SgBarOrd (sp : Nat) (i k : Nat) : Prop :=
  ∃ b g sg fl mask li lk, i < b ∧ b < k ∧
    (u[i]?.bind SyncItem.simdLane?) = some (g, sg, li) ∧
    (u[k]?.bind SyncItem.simdLane?) = some (g, sg, lk) ∧
    u[b]? = some (.sgBar g sg fl true mask) ∧ flagsCover fl sp = true ∧
    laneInMask mask li = true ∧ laneInMask mask lk = true

def ExecBarOrd (i k : Nat) : Prop :=
  ∃ b x y fl part, i < b ∧ b < k ∧ u[i]? = some x ∧ u[k]? = some y ∧
    x.tg = y.tg ∧ u[b]? = some (.bar x.tg fl part) ∧
    partAllows part x = true ∧ partAllows part y = true

def ExecSgBarOrd (i k : Nat) : Prop :=
  ∃ b g sg fl mask li lk, i < b ∧ b < k ∧
    (u[i]?.bind SyncItem.simdLane?) = some (g, sg, li) ∧
    (u[k]?.bind SyncItem.simdLane?) = some (g, sg, lk) ∧
    u[b]? = some (.sgBar g sg fl true mask) ∧
    laneInMask mask li = true ∧ laneInMask mask lk = true

def ExecIntraOrd (i k : Nat) : Prop := Po u i k ∨ ExecBarOrd u i k ∨ ExecSgBarOrd u i k

private def HasOrdAccess (ord : Nat → Nat → Prop) (isOrd : IR.Ordering → Bool)
    (sp x f : Nat) (sc : SyncScope) : Prop :=
  ∃ a o s0 rmw, u[x]? = some (.acc a o s0 rmw) ∧ a.atomic = true ∧
    ((f = x ∧ isOrd o = true ∧ sc = s0) ∨
      (ord f x ∧ ∃ g j o' fl, u[f]? = some (.fence g j o' sc fl) ∧ isOrd o' = true ∧ flagsCover fl sp = true))

def Release (sp : Nat) (p w : Nat) (sc : SyncScope) : Prop := HasOrdAccess u (Po u) isRel sp w p sc
def OverRelease (sp : Nat) (p w : Nat) (sc : SyncScope) : Prop := HasOrdAccess u (ExecIntraOrd u) isRel sp w p sc

inductive ReleaseSeq (rf : Nat → Nat → Loc → Prop) (sp : Nat) : Nat → Nat → Fp → SyncScope → Prop
  | head {p w : Nat} {fp : Fp} {sw : SyncScope} :
      WritesFp u w fp → Release u sp p w sw → ReleaseSeq rf sp p w fp sw
  | rmw {p w1 w2 : Nat} {x : Loc} {fp : Fp} {sw1 sw2 : SyncScope} {g1 t1 g2 t2 : Nat} :
      ReleaseSeq rf sp p w1 fp sw1 → rf w1 w2 x → IsRmwAt u w2 fp sw2 →
      (u[w1]?.bind SyncItem.thread?) = some (g1, t1) → (u[w2]?.bind SyncItem.thread?) = some (g2, t2) →
      sw1.includes g1 t1 g2 t2 = true → sw2.includes g1 t1 g2 t2 = true → ReleaseSeq rf sp p w2 fp sw2
  | poLoc {p w1 w2 : Nat} {fp : Fp} {sw1 sw2 : SyncScope} {g1 t1 g2 t2 : Nat} :
      ReleaseSeq rf sp p w1 fp sw1 → Po u w1 w2 → IsAtomicWriteAt u w2 fp sw2 →
      (u[w1]?.bind SyncItem.thread?) = some (g1, t1) → (u[w2]?.bind SyncItem.thread?) = some (g2, t2) →
      sw1.includes g1 t1 g2 t2 = true → sw2.includes g1 t1 g2 t2 = true → ReleaseSeq rf sp p w2 fp sw2

def Acquire (sp : Nat) (r q : Nat) (sc : SyncScope) : Prop := HasOrdAccess u (fun q r => Po u r q) isAcq sp r q sc
def OverAcquire (sp : Nat) (r q : Nat) (sc : SyncScope) : Prop := HasOrdAccess u (fun q r => ExecIntraOrd u r q) isAcq sp r q sc

def SyncSw (rf : Nat → Nat → Loc → Prop) (sp : Nat) (p q : Nat) : Prop :=
  ∃ w r x fp sw sr gw tw gr tr,
    rf w r x ∧ ReleaseSeq u rf sp p w fp sw ∧ ReadsFp u r fp ∧ Acquire u sp r q sr ∧
    (u[w]?.bind SyncItem.thread?) = some (gw, tw) ∧ (u[r]?.bind SyncItem.thread?) = some (gr, tr) ∧
    sw.includes gw tw gr tr = true ∧ sr.includes gw tw gr tr = true

inductive SyncHb (rf : Nat → Nat → Loc → Prop) (sp : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → SyncHb rf sp i k
  | bar {i k : Nat} : BarOrd u sp i k → SyncHb rf sp i k
  | sgBar {i k : Nat} : SgBarOrd u sp i k → SyncHb rf sp i k
  | sw {i k : Nat} : SyncSw u rf sp i k → SyncHb rf sp i k
  | trans {i j k : Nat} : SyncHb rf sp i j → SyncHb rf sp j k → SyncHb rf sp i k

inductive OverReleaseSeq (sp : Nat) : Nat → Nat → Fp → SyncScope → Prop
  | head {p w : Nat} {fp : Fp} {sw : SyncScope} :
      WritesFp u w fp → OverRelease u sp p w sw → OverReleaseSeq sp p w fp sw
  | rmw {p w1 w2 : Nat} {fp : Fp} {sw1 sw2 : SyncScope} {g1 t1 g2 t2 : Nat} :
      OverReleaseSeq sp p w1 fp sw1 → IsRmwAt u w2 fp sw2 →
      (u[w1]?.bind SyncItem.thread?) = some (g1, t1) → (u[w2]?.bind SyncItem.thread?) = some (g2, t2) →
      sw1.includes g1 t1 g2 t2 = true → sw2.includes g1 t1 g2 t2 = true → OverReleaseSeq sp p w2 fp sw2
  | poLoc {p w1 w2 : Nat} {fp : Fp} {sw1 sw2 : SyncScope} {g1 t1 g2 t2 : Nat} :
      OverReleaseSeq sp p w1 fp sw1 → Po u w1 w2 → IsAtomicWriteAt u w2 fp sw2 →
      (u[w1]?.bind SyncItem.thread?) = some (g1, t1) → (u[w2]?.bind SyncItem.thread?) = some (g2, t2) →
      sw1.includes g1 t1 g2 t2 = true → sw2.includes g1 t1 g2 t2 = true → OverReleaseSeq sp p w2 fp sw2

def OverSw (sp : Nat) (p q : Nat) : Prop :=
  ∃ w r fp sw sr gw tw gr tr,
    ReadsFp u r fp ∧ OverReleaseSeq u sp p w fp sw ∧ OverAcquire u sp r q sr ∧
    (u[w]?.bind SyncItem.thread?) = some (gw, tw) ∧ (u[r]?.bind SyncItem.thread?) = some (gr, tr) ∧
    sw.includes gw tw gr tr = true ∧ sr.includes gw tw gr tr = true

inductive OverHb (sp : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → OverHb sp i k
  | bar {i k : Nat} : BarOrd u sp i k → OverHb sp i k
  | sgBar {i k : Nat} : SgBarOrd u sp i k → OverHb sp i k
  | sw {i k : Nat} : OverSw u sp i k → OverHb sp i k
  | trans {i j k : Nat} : OverHb sp i j → OverHb sp j k → OverHb sp i k

theorem atomicSyncExempt_iff (a b : Acc) (sa sb : SyncScope) :
    atomicSyncExempt a b sa sb = true ↔
      a.atomic = true ∧ b.atomic = true ∧ a.loc = b.loc ∧ a.size = b.size ∧
      sa.includes a.tg a.th b.tg b.th = true ∧ sb.includes a.tg a.th b.tg b.th = true := by
  unfold atomicSyncExempt; simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

def SyncDataRace (rf : Nat → Nat → Loc → Prop) (i k : Nat) (x : Loc) : Prop :=
  ∃ a b o o' sc sc' rmw rmw', u[i]? = some (.acc a o sc rmw) ∧ u[k]? = some (.acc b o' sc' rmw') ∧
    a.covers x = true ∧ b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
    atomicSyncExempt a b sc sc' = false ∧ ¬ SyncHb u rf x.space i k ∧ ¬ SyncHb u rf x.space k i

end Model

private theorem hasOrdAccess_mono {u : Array SyncItem} {o1 o2 : Nat → Nat → Prop} {isOrd : IR.Ordering → Bool}
    {sp x f : Nat} {sc : SyncScope} (hmono : ∀ a b, o1 a b → o2 a b)
    (h : HasOrdAccess u o1 isOrd sp x f sc) : HasOrdAccess u o2 isOrd sp x f sc :=
  let ⟨a, o, s0, rmw, hwu, hat, hc⟩ := h
  ⟨a, o, s0, rmw, hwu, hat, hc.elim .inl fun ⟨ho, h2⟩ => .inr ⟨hmono _ _ ho, h2⟩⟩

theorem release_le_overRelease {u : Array SyncItem} {sp p w : Nat} {sc : SyncScope}
    (h : Release u sp p w sc) : OverRelease u sp p w sc := hasOrdAccess_mono (fun _ _ => .inl) h

theorem acquire_le_overAcquire {u : Array SyncItem} {sp r q : Nat} {sc : SyncScope}
    (h : Acquire u sp r q sc) : OverAcquire u sp r q sc := hasOrdAccess_mono (fun _ _ => .inl) h

theorem releaseSeq_le_overReleaseSeq {u : Array SyncItem} {rf : Nat → Nat → Loc → Prop}
    {sp p w : Nat} {fp : Fp} {sw : SyncScope}
    (h : ReleaseSeq u rf sp p w fp sw) : OverReleaseSeq u sp p w fp sw := by
  induction h with
  | head hw hr => exact .head hw (release_le_overRelease hr)
  | rmw _ _ hrmw h1 h2 hi1 hi2 ih => exact .rmw ih hrmw h1 h2 hi1 hi2
  | poLoc _ hpo haw h1 h2 hi1 hi2 ih => exact .poLoc ih hpo haw h1 h2 hi1 hi2

theorem syncHb_le_overHb {u : Array SyncItem} {rf : Nat → Nat → Loc → Prop} (_hrf : ValidRf u rf)
    {sp i k : Nat} (h : SyncHb u rf sp i k) : OverHb u sp i k := by
  induction h with
  | po h => exact .po h | bar h => exact .bar h | sgBar h => exact .sgBar h
  | sw h =>
    obtain ⟨w, r, _, fp, sw, sr, gw, tw, gr, tr, _, hseq, hrd, hacq, hwt, hrt, hisw, hisr⟩ := h
    exact .sw ⟨w, r, fp, sw, sr, gw, tw, gr, tr, hrd, releaseSeq_le_overReleaseSeq hseq,
      acquire_le_overAcquire hacq, hwt, hrt, hisw, hisr⟩
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-! ## Certified non-reachability via forward-closed cuts (`checkCutB`) -/

theorem not_overHb_of_closed {u : Array SyncItem} {sp : Nat} {R : Array Bool} {i k : Nat}
    (hi : inR R i = true) (hk : inR R k = false)
    (hPo : ∀ a b, inR R a = true → Po u a b → inR R b = true)
    (hBar : ∀ a b, inR R a = true → BarOrd u sp a b → inR R b = true)
    (hSg : ∀ a b, inR R a = true → SgBarOrd u sp a b → inR R b = true)
    (hSw : ∀ p q, inR R p = true → OverSw u sp p q → inR R q = true) :
    ¬ OverHb u sp i k := fun h => by
  have hcl : ∀ a b, OverHb u sp a b → inR R a = true → inR R b = true := fun a b hab => by
    induction hab with
    | po h => exact fun ha => hPo _ _ ha h | bar h => exact fun ha => hBar _ _ ha h
    | sgBar h => exact fun ha => hSg _ _ ha h | sw h => exact fun ha => hSw _ _ ha h
    | trans _ _ ih1 ih2 => exact fun ha => ih2 (ih1 ha)
  have := hcl i k h hi; simp [hk] at this

/-! ### 1. Program-order closure checker (`checkPoB`) -/

private theorem checkPoGo_sound {u : Array SyncItem} {R : Array Bool} (j : Nat)
    (seen : Std.HashSet (Nat × Nat)) (h : checkPoGo u R j seen = true)
    (hInv : ∀ a p, a < j → inR R a = true → (u[a]?.bind SyncItem.thread?) = some p → seen.contains p = true) :
    ∀ a b, b ≥ j → inR R a = true → Po u a b → inR R b = true := by
  unfold checkPoGo at h; split at h
  · rename_i hj; have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    cases ht : u[j].thread? with
    | none =>
      rw [ht] at h; intro a b hbj ha hpo
      by_cases heq : b = j
      · subst heq; obtain ⟨_, _, _, hb⟩ := hpo; simp [hget, ht] at hb
      · refine checkPoGo_sound (j + 1) seen h (fun a' p ha' har hap => ?_) a b (by omega) ha hpo
        by_cases haeq : a' = j
        · subst haeq; simp [hget, ht] at hap
        · exact hInv a' p (by omega) har hap
    | some p0 =>
      rw [ht] at h; dsimp only at h
      have hnotbad : (seen.contains p0 && !inR R j) = false := by cases hc : (seen.contains p0 && !inR R j) <;> simp_all
      simp only [hnotbad, Bool.false_eq_true, ↓reduceIte] at h
      let seen' := if inR R j then seen.insert p0 else seen
      have hInv' : ∀ a p, a < j + 1 → inR R a = true → (u[a]?.bind SyncItem.thread?) = some p →
          seen'.contains p = true := fun a p ha har hap => by
        by_cases haeq : a = j
        · subst haeq; simp only [hget, Option.bind_some, ht, Option.some.injEq] at hap; subst hap; simp [seen', har]
        · have hprev := hInv a p (by omega) har hap; dsimp only [seen']; split <;> first | exact hs_insert_mono hprev | exact hprev
      intro a b hbj ha hpo
      by_cases heq : b = j
      · subst heq; obtain ⟨hab, p, hap, hbp⟩ := hpo
        simp only [hget, Option.bind_some, ht, Option.some.injEq] at hbp; subst hbp
        have hsp := hInv a p0 hab ha hap; cases hr : inR R b <;> simp_all
      · exact checkPoGo_sound (j + 1) seen' h hInv' a b (by omega) ha hpo
  · intro a b hbj _ ⟨_, _, _, hbp⟩
    cases hget : u[b]? with
    | none => simp [hget] at hbp
    | some _ => have := (Array.getElem?_eq_some_iff.mp hget).1; omega
termination_by u.size - j

theorem checkPoB_sound {u : Array SyncItem} {R : Array Bool} (h : checkPoB u R = true) :
    ∀ a b, inR R a = true → Po u a b → inR R b = true :=
  fun a b ha hpo => checkPoGo_sound 0 {} h (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _)) a b (Nat.zero_le _) ha hpo

/-! ### 2. Threadgroup barrier closure checker (`checkBarB`) -/

private theorem barState_reached_mono_onBar {bs : BarState} {g : Nat} {part : Option (Array Bool)}
    {y : SyncItem} (h : bs.reached y = true) : (bs.onBar g part).reached y = true := by
  unfold BarState.onBar; cases part <;> dsimp only <;> split
  · simp only [BarState.reached, Bool.or_eq_true] at h ⊢; exact h.elim (.inl ∘ hs_insert_mono) .inr
  · exact h
  · simp only [BarState.reached, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact .inl h1
    · right; cases hyt : y.thread? <;> rw [hyt] at h2 <;> first | exact hs_insert_mono h2 | exact insertPartBy_mono h2
  · exact h

private theorem recordSeen_mono (bs : BarState) (x : SyncItem) :
    (∀ g, bs.seenTg.contains g = true → (bs.recordSeen x).seenTg.contains g = true) ∧
    (∀ g, bs.seenNonTh.contains g = true → (bs.recordSeen x).seenNonTh.contains g = true) ∧
    (∀ p, bs.seenTh.contains p = true → (bs.recordSeen x).seenTh.contains p = true) := by
  unfold BarState.recordSeen; cases x.thread? <;>
    exact ⟨fun _ h => hs_insert_mono h, fun _ h => by first | exact hs_insert_mono h | exact h,
           fun _ h => by first | exact hs_insert_mono h | exact h⟩

structure BarInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (bs : BarState) : Prop where
  seenTg : ∀ a x, a < j → inR R a = true → u[a]? = some x → bs.seenTg.contains x.tg = true
  seenNonTh : ∀ a x, a < j → inR R a = true → u[a]? = some x → x.thread? = none → bs.seenNonTh.contains x.tg = true
  seenTh : ∀ a x g th, a < j → inR R a = true → u[a]? = some x → x.thread? = some (g, th) → bs.seenTh.contains (x.tg, th) = true
  bar : ∀ a c x fl part y, a < c → c < j → inR R a = true → u[a]? = some x →
    u[c]? = some (.bar x.tg fl part) → flagsCover fl sp = true →
    partAllows part x = true → x.tg = y.tg → partAllows part y = true → bs.reached y = true

private theorem checkBarGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (j : Nat)
    (bs : BarState) (h : checkBarGo u sp R j bs = true) (hI : BarInv u sp R j bs) :
    ∀ a b, b ≥ j → inR R a = true → BarOrd u sp a b → inR R b = true := by
  unfold checkBarGo at h; split at h
  · rename_i hj; have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    dsimp only at h; let x0 := u[j]
    have hnotbad : (bs.reached x0 && !inR R j) = false := by cases hc : (bs.reached x0 && !inR R j) <;> simp_all [x0]
    change (if (bs.reached x0 && !inR R j) = true then false else _) = true at h
    simp only [hnotbad, Bool.false_eq_true, ↓reduceIte] at h
    let bs1 := if inR R j then bs.recordSeen x0 else bs
    let bs2 := match x0 with | .bar g' fl part => if flagsCover fl sp then bs.onBar g' part else bs | _ => bs
    let bs' : BarState := { seenTg := bs1.seenTg, seenNonTh := bs1.seenNonTh, seenTh := bs1.seenTh,
                            barTgAll := bs2.barTgAll, barNonTh := bs2.barNonTh, barTh := bs2.barTh }
    have hrm := recordSeen_mono bs x0
    have hI' : BarInv u sp R (j + 1) bs' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a x ha har hax; by_cases haeq : a = j
        · subst haeq; rw [hget] at hax; cases hax
          simp only [bs', bs1, BarState.recordSeen, har, ↓reduceIte]; cases x0.thread? <;> exact hs_insert_self _ _
        · have hp := hI.seenTg a x (by omega) har hax; dsimp only [bs', bs1]; split <;> first | exact hrm.1 _ hp | exact hp
      · intro a x ha har hax hnt; by_cases haeq : a = j
        · subst haeq; rw [hget] at hax; cases hax
          dsimp only [bs', bs1, BarState.recordSeen]; rw [ite_eq_left har, hnt]; exact hs_insert_self _ _
        · have hp := hI.seenNonTh a x (by omega) har hax hnt; dsimp only [bs', bs1]; split <;> first | exact hrm.2.1 _ hp | exact hp
      · intro a x g th ha har hax hth; by_cases haeq : a = j
        · subst haeq; rw [hget] at hax; cases hax
          dsimp only [bs', bs1, BarState.recordSeen]; rw [ite_eq_left har, hth]; exact hs_insert_self _ _
        · have hp := hI.seenTh a x g th (by omega) har hax hth; dsimp only [bs', bs1]; split <;> first | exact hrm.2.2 _ hp | exact hp
      · intro a c x fl part y hac hcj har hax hcb hfl hpx hxy hpy; change bs2.reached y = true
        by_cases hceq : c = j
        · subst hceq; have hx0 : x0 = .bar x.tg fl part := Option.some.inj (hget.symm.trans hcb)
          simp only [bs2, hx0, hfl, ↓reduceIte, BarState.onBar]
          cases part with
          | none => simp only [hI.seenTg a x hac har hax, ↓reduceIte, BarState.reached, ← hxy, hs_insert_self, Bool.true_or]
          | some ps =>
            have hhit : (bs.seenNonTh.contains x.tg ||
                (List.range ps.size).any fun th => ps.getD th false && bs.seenTh.contains (x.tg, th)) = true := by
              simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
              cases hxt : x.thread? with
              | none => exact .inl (hI.seenNonTh a x hac har hax hxt)
              | some p =>
                have hps : ps.getD p.2 false = true := by simpa [partAllows, partAllowsTh, hxt] using hpx
                exact .inr ⟨p.2, List.mem_range.mpr (array_getD_true_lt hps), hps, hI.seenTh a x p.1 p.2 hac har hax hxt⟩
            simp only [hhit, ↓reduceIte, BarState.reached, ← hxy, Bool.or_eq_true]; right
            cases hyt : y.thread? with
            | none => exact hs_insert_self _ _
            | some p => exact insertPartBy_mem bs.barTh (fun th => (x.tg, th)) (by simpa [partAllows, partAllowsTh, hyt] using hpy)
        · have hprev := hI.bar a c x fl part y hac (by omega) har hax hcb hfl hpx hxy hpy
          dsimp only [bs2]; cases x0 with
          | bar _ _ _ => dsimp only; split <;> first | exact barState_reached_mono_onBar hprev | exact hprev
          | _ => exact hprev
    intro a b hbj ha hbo
    by_cases heq : b = j
    · subst heq; obtain ⟨c, x, y, fl, part, hac, hcb, hax, hby, hxy, hbarc, hfl, hpx, hpy⟩ := hbo
      rw [hget] at hby; cases hby
      have hbt := hI.bar a c x fl part x0 hac hcb ha hax hbarc hfl hpx hxy hpy
      cases hr : inR R b <;> simp_all
    · exact checkBarGo_sound (j + 1) bs' h hI' a b (by omega) ha hbo
  · intro a b hbj _ ⟨_, _, _, _, _, _, _, _, hby, _⟩
    have := (Array.getElem?_eq_some_iff.mp hby).1; omega
termination_by u.size - j

theorem checkBarB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (h : checkBarB u sp R = true) :
    ∀ a b, inR R a = true → BarOrd u sp a b → inR R b = true :=
  fun a b ha hbo => checkBarGo_sound 0 {} h
    ⟨fun _ _ h0 => absurd h0 (Nat.not_lt_zero _), fun _ _ h0 => absurd h0 (Nat.not_lt_zero _),
     fun _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
    a b (Nat.zero_le _) ha hbo

/-! ### 3. SIMD-group memory barrier closure checker (`checkSgBarB`) -/

private theorem checkSgBarGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (j : Nat)
    (seenLanes barLanes : Std.HashMap (Nat × Nat) UInt32) (h : checkSgBarGo u sp R j seenLanes barLanes = true)
    (hSeen : ∀ a g sg l, a < j → inR R a = true → (u[a]?.bind SyncItem.simdLane?) = some (g, sg, l) →
      laneInMask (seenLanes.getD (g, sg) 0) l = true)
    (hBar : ∀ a c g sg fl mask li lk, a < c → c < j → inR R a = true →
      (u[a]?.bind SyncItem.simdLane?) = some (g, sg, li) → u[c]? = some (.sgBar g sg fl true mask) →
      flagsCover fl sp = true → laneInMask mask li = true → laneInMask mask lk = true →
      laneInMask (barLanes.getD (g, sg) 0) lk = true) :
    ∀ a b, b ≥ j → inR R a = true → SgBarOrd u sp a b → inR R b = true := by
  unfold checkSgBarGo at h; split at h
  · rename_i hj; have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    dsimp only at h; let x0 := u[j]
    have hnf : (match x0.simdLane? with
      | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j | none => false) = false := by
      cases hx : x0.simdLane? with
      | none => rfl
      | some p => rcases p with ⟨g, sg, l⟩; have hx' : u[j].simdLane? = some (g, sg, l) := hx
                  rw [hx'] at h; cases hc : (laneInMask (barLanes.getD (g, sg) 0) l && !inR R j) <;> simp_all
    let seenLanes' := match x0.simdLane? with
      | some (g, sg, l) => if inR R j then hmOr32 seenLanes (g, sg) (laneBit l) else seenLanes | none => seenLanes
    let barLanes' := match x0 with
      | .sgBar g sg fl true mask =>
        if flagsCover fl sp && ((seenLanes.getD (g, sg) 0 &&& mask) != 0) then hmOr32 barLanes (g, sg) mask else barLanes
      | _ => barLanes
    have hstep : checkSgBarGo u sp R (j + 1) seenLanes' barLanes' = true := by
      change (if (match x0.simdLane? with | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j | none => false) = true
        then false else checkSgBarGo u sp R (j + 1) seenLanes' barLanes') = true at h
      simpa only [hnf, Bool.false_eq_true, ↓reduceIte] using h
    have hSeen' : ∀ a g sg l, a < j + 1 → inR R a = true → (u[a]?.bind SyncItem.simdLane?) = some (g, sg, l) →
        laneInMask (seenLanes'.getD (g, sg) 0) l = true := fun a g sg l ha har has => by
      by_cases haeq : a = j
      · subst haeq; simp only [hget, Option.bind_some] at has
        dsimp only [seenLanes']; rw [has]; simp only [har, ↓reduceIte]; exact hmOr32_self (laneInMask_self l)
      · have hp := hSeen a g sg l (by omega) har has
        dsimp only [seenLanes']; cases x0.simdLane? with
        | none => exact hp
        | some _ =>
          dsimp only; split
          · exact hmOr32_mono hp
          · exact hp
    have hBar' : ∀ a c g sg fl mask li lk, a < c → c < j + 1 → inR R a = true →
        (u[a]?.bind SyncItem.simdLane?) = some (g, sg, li) → u[c]? = some (.sgBar g sg fl true mask) →
        flagsCover fl sp = true → laneInMask mask li = true → laneInMask mask lk = true →
        laneInMask (barLanes'.getD (g, sg) 0) lk = true := fun a c g sg fl mask li lk hac hcj har has hcsg hfl hmi hmk => by
      by_cases hceq : c = j
      · subst hceq; have hx0 : x0 = .sgBar g sg fl true mask := Option.some.inj (hget.symm.trans hcsg)
        have hhit := and_ne_zero_of_laneInMask (hSeen a g sg li hac har has) hmi
        dsimp only [barLanes']; rw [hx0]; simp only [hfl, hhit, Bool.and_self, ↓reduceIte]; exact hmOr32_self hmk
      · have hp := hBar a c g sg fl mask li lk hac (by omega) har has hcsg hfl hmi hmk
        dsimp only [barLanes']; cases x0 with
        | sgBar _ _ _ imb' _ => cases imb' with
          | false => exact hp
          | true =>
            dsimp only; split
            · exact hmOr32_mono hp
            · exact hp
        | _ => exact hp
    intro a b hbj ha hsg
    by_cases heq : b = j
    · subst heq; obtain ⟨c, g, sg, fl, mask, li, lk, hac, hcb, has, hbs, hcsg, hfl, hmi, hmk⟩ := hsg
      simp only [hget, Option.bind_some] at hbs
      have hbt := hBar a c g sg fl mask li lk hac hcb ha has hcsg hfl hmi hmk
      rw [hbs] at hnf; cases hr : inR R b <;> simp_all
    · exact checkSgBarGo_sound (j + 1) seenLanes' barLanes' hstep hSeen' hBar' a b (by omega) ha hsg
  · intro a b hbj _ ⟨_, _, _, _, _, _, _, _, _, _, hbs, _⟩
    cases hget : u[b]? with
    | none => simp [hget] at hbs
    | some _ => have := (Array.getElem?_eq_some_iff.mp hget).1; omega
termination_by u.size - j

theorem checkSgBarB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (h : checkSgBarB u sp R = true) :
    ∀ a b, inR R a = true → SgBarOrd u sp a b → inR R b = true :=
  fun a b ha hsg => checkSgBarGo_sound 0 {} {} h
    (fun _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _))
    (fun _ _ _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)) a b (Nat.zero_le _) ha hsg

/-! ### 4. Synchronizes-with & release-sequence closure checker (`checkOverSwB`) -/

def PubHas (P : Pub) (sw : SyncScope) (gw tw : Nat) (fp : Fp) : Prop :=
  match sw with
  | .device => P.dev.contains fp = true ∧ P.tg.contains (fp, gw) = true ∧ P.th.contains (fp, gw, tw) = true
  | .threadgroup => P.tg.contains (fp, gw) = true ∧ P.th.contains (fp, gw, tw) = true
  | .thread => True

private theorem pubHas_of_covers {P : Pub} {sw : SyncScope} {gw tw : Nat} {fp : Fp}
    (h : P.covers sw gw tw fp = true) : PubHas P sw gw tw fp := by
  cases sw <;> simp_all [Pub.covers, PubHas]

private theorem pubHas_add_self (P : Pub) (sw : SyncScope) (gw tw : Nat) (fp : Fp) :
    PubHas (P.add sw gw tw fp) sw gw tw fp := by
  cases sw <;> simp [PubHas, Pub.add, Std.HashSet.contains_insert]

private theorem pubHas_add_mono {P : Pub} {sw sw' : SyncScope} {gw tw gw' tw' : Nat} {fp fp' : Fp}
    (h : PubHas P sw gw tw fp) : PubHas (P.add sw' gw' tw' fp') sw gw tw fp := by
  cases sw <;> cases sw' <;> simp [PubHas, Pub.add, Std.HashSet.contains_insert] at h ⊢ <;> simp_all

private theorem pubHit_of_pubHas {P : Pub} {sw sr : SyncScope} {gw tw gr tr : Nat} {fp : Fp}
    (hp : PubHas P sw gw tw fp) (hsw : sw.includes gw tw gr tr = true) (hsr : sr.includes gw tw gr tr = true) :
    P.hit sr gr fp = true := by
  cases sr <;> cases sw <;> simp only [SyncScope.includes, beq_iff_eq] at hsw hsr <;>
    simp only [PubHas] at hp <;> simp only [Pub.hit, Bool.or_eq_true] <;> simp_all

private theorem pubHas_propRmwGo_mono {u : Array SyncItem} (j : Nat) {P : Pub}
    {gw tw : Nat} {fp : Fp} {s : SyncScope} (h : PubHas P s gw tw fp) :
    PubHas (propRmwGo u j P) s gw tw fp := by
  unfold propRmwGo; split
  · refine pubHas_propRmwGo_mono (j + 1) ?_
    cases u[j] with
    | acc _ _ sc rmw =>
      cases rmw <;> cases sc
      all_goals
        dsimp only
        first
        | exact h
        | (split
           · split
             · exact pubHas_add_mono h
             · exact h
           · exact h)
    | _ => exact h
  · exact h
termination_by u.size - j

private theorem pubHas_propRmwPub_mono {u : Array SyncItem} {P : Pub} {s : SyncScope}
    {gw tw : Nat} {fp : Fp} (h : PubHas P s gw tw fp) : PubHas (propRmwPub u P) s gw tw fp :=
  pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 h)))

private theorem checkRmwClosedGo_sound {u : Array SyncItem} {P : Pub} (j : Nat)
    (h : checkRmwClosedGo u P j = true) :
    (∀ w fp sw gw tw, j ≤ w → IsRmwAt u w fp sw → (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.hit sw gw fp = true → PubHas P sw gw tw fp) ∧
    (∀ w fp sw gw tw, j ≤ w → IsAtomicWriteAt u w fp sw → (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.tg.contains (fp, gw) = true → P.th.contains (fp, gw, tw) = true → PubHas P sw gw tw fp) := by
  unfold checkRmwClosedGo at h; split at h
  · rename_i hj; have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    obtain ⟨hok, hrest⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨ihRmw, ihPo⟩ := checkRmwClosedGo_sound (j + 1) hrest
    have hrmwAt (a : Acc) (o : IR.Ordering) (sw : SyncScope) (fp : Fp)
        (hu : u[j] = .acc a o sw true) (hat : a.atomic = true) (hwr : a.write = true)
        (hfp : (a.loc, a.size) = fp) (hhit : P.hit sw a.tg fp = true) : PubHas P sw a.tg a.th fp := by
      rw [hu] at hok; dsimp only at hok
      simp only [hat, hwr, hfp, hhit, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_or] at hok
      exact pubHas_of_covers hok
    refine ⟨fun w fp sw gw tw hw hrmw hwt hhit => ?_, fun w fp sw gw tw hw haw hwt htg hth => ?_⟩
    · by_cases hweq : w = j
      · subst hweq; obtain ⟨a, o, hwu, hat, hwr, hloc, hsz⟩ := hrmw
        rw [hwu] at hwt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, rfl⟩ := hwt
        exact hrmwAt a o sw fp (Option.some.inj (hget.symm.trans hwu)) hat hwr (Prod.ext hloc hsz) hhit
      · exact ihRmw w fp sw gw tw (by omega) hrmw hwt hhit
    · by_cases hweq : w = j
      · subst hweq; obtain ⟨a, o, rmw, hwu, hat, hwr, hloc, hsz⟩ := haw
        have hu := Option.some.inj (hget.symm.trans hwu)
        rw [hwu] at hwt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, rfl⟩ := hwt; have hfp : (a.loc, a.size) = fp := Prod.ext hloc hsz
        cases sw with
        | thread => trivial
        | threadgroup => exact ⟨htg, hth⟩
        | device => cases rmw with
          | true => exact hrmwAt a o .device fp hu hat hwr hfp (by simp [Pub.hit, htg])
          | false =>
            rw [hu] at hok; dsimp only at hok
            simp only [hat, hwr, hfp, hth, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
            exact ⟨hok.1, hok.2, hth⟩
      · exact ihPo w fp sw gw tw (by omega) haw hwt htg hth
  · refine ⟨fun w _ _ _ _ hw ⟨_, _, hwu, _⟩ _ _ => ?_, fun w _ _ _ _ hw ⟨_, _, _, hwu, _⟩ _ _ _ => ?_⟩ <;>
      (have := (Array.getElem?_eq_some_iff.mp hwu).1; omega)
termination_by u.size - j

private theorem checkRmwClosedB_sound {u : Array SyncItem} {P : Pub} (h : checkRmwClosedB u P = true) :
    (∀ w fp sw gw tw, IsRmwAt u w fp sw → (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.hit sw gw fp = true → PubHas P sw gw tw fp) ∧
    (∀ w fp sw gw tw, IsAtomicWriteAt u w fp sw → (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.tg.contains (fp, gw) = true → P.th.contains (fp, gw, tw) = true → PubHas P sw gw tw fp) :=
  let ⟨h1, h2⟩ := checkRmwClosedGo_sound 0 h
  ⟨fun _ _ _ _ _ => h1 _ _ _ _ _ (Nat.zero_le _), fun _ _ _ _ _ => h2 _ _ _ _ _ (Nat.zero_le _)⟩

private theorem ftOnPartBarSc_mono {ft : FTrack} {g : Nat} {ps : Array Bool} {sc : SyncScope}
    {b : Std.HashSet (Nat × Nat × SyncScope)} {k : Nat × Nat × SyncScope}
    (h : b.contains k = true) : (ftOnPartBarSc ft g ps sc b).contains k = true := by
  unfold ftOnPartBarSc; split <;> first | exact insertPartBy_mono h | exact h

private theorem ftOnPartBarSc_hit {ft : FTrack} {g th th' : Nat} {ps : Array Bool} {sc : SyncScope}
    (b : Std.HashSet (Nat × Nat × SyncScope)) (hth : ft.th.contains (g, th, sc) = true)
    (hp : ps.getD th false = true) (hp' : ps.getD th' false = true) :
    (ftOnPartBarSc ft g ps sc b).contains (g, th', sc) = true := by
  unfold ftOnPartBarSc
  have hcond : ((List.range ps.size).any fun t => ps.getD t false && ft.th.contains (g, t, sc)) = true :=
    List.any_eq_true.mpr ⟨th, List.mem_range.mpr (array_getD_true_lt hp), by simp [hp, hth]⟩
  rw [ite_eq_left hcond]; exact insertPartBy_mem b (fun t => (g, t, sc)) hp'

private theorem ft_onBar_mono {ft : FTrack} {g g' th' : Nat} {part : Option (Array Bool)} {sc : SyncScope}
    (h : ft.tgBar.contains (g', sc) = true ∨ ft.tgBarTh.contains (g', th', sc) = true) :
    (ft.onBar g part).tgBar.contains (g', sc) = true ∨ (ft.onBar g part).tgBarTh.contains (g', th', sc) = true := by
  unfold FTrack.onBar; cases part with
  | none => exact h.elim (fun h1 => .inl (hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_mono h1)))) .inr
  | some ps => exact h.elim .inl (fun h2 => .inr (ftOnPartBarSc_mono (ftOnPartBarSc_mono (ftOnPartBarSc_mono h2))))

private theorem ft_onBar_hit {ft : FTrack} {g th th' : Nat} {part : Option (Array Bool)} {sc : SyncScope}
    (hth : ft.th.contains (g, th, sc) = true) (hseen : ft.tgSeen.contains (g, sc) = true)
    (hp : partAllowsTh part th = true) (hp' : partAllowsTh part th' = true) :
    (ft.onBar g part).tgBar.contains (g, sc) = true ∨ (ft.onBar g part).tgBarTh.contains (g, th', sc) = true := by
  unfold FTrack.onBar; cases part with
  | none =>
    left; cases sc
    · exact hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_self hseen))
    · exact hsInsertIf_mono (hsInsertIf_self hseen)
    · exact hsInsertIf_self hseen
  | some ps =>
    right; simp only [partAllowsTh] at hp hp'; cases sc
    · exact ftOnPartBarSc_mono (ftOnPartBarSc_mono (ftOnPartBarSc_hit _ hth hp hp'))
    · exact ftOnPartBarSc_mono (ftOnPartBarSc_hit _ hth hp hp')
    · exact ftOnPartBarSc_hit _ hth hp hp'

private theorem ft_onSgBar_mono {ft : FTrack} {g sg g' sg' l : Nat} {isMemBar : Bool} {mask : UInt32} {sc : SyncScope}
    (h : laneInMask (ft.sgBar.getD (g', sg', sc) 0) l = true) :
    laneInMask ((ft.onSgBar g sg isMemBar mask).sgBar.getD (g', sg', sc) 0) l = true := by
  unfold FTrack.onSgBar; cases isMemBar; · exact h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact hmOr32If_mono (hmOr32If_mono (hmOr32If_mono h))

private theorem ft_onSgBar_hit {ft : FTrack} {g sg li lk : Nat} {mask : UInt32} {sc : SyncScope}
    (hs : laneInMask (ft.sgSeen.getD (g, sg, sc) 0) li = true)
    (hmi : laneInMask mask li = true) (hmk : laneInMask mask lk = true) :
    laneInMask ((ft.onSgBar g sg true mask).sgBar.getD (g, sg, sc) 0) lk = true := by
  have hhit := and_ne_zero_of_laneInMask hs hmi
  unfold FTrack.onSgBar; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases sc
  · exact hmOr32If_mono (hmOr32If_mono (hmOr32If_self hhit hmk))
  · exact hmOr32If_mono (hmOr32If_self hhit hmk)
  · exact hmOr32If_self hhit hmk

private theorem laneInMask_mod (mask : UInt32) (th : Nat) :
    laneInMask mask (th % SIMD) = laneInMask mask th := by simp [laneInMask, laneBit]

private structure FenceInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (fwd : Bool)
    (j : Nat) (ft : FTrack) : Prop where
  th : ∀ p g th o sc fl, (if fwd then p < j else j ≤ p) → inR R p = fwd →
    u[p]? = some (.fence g th o sc fl) → (if fwd then isRel o else isAcq o) = true → flagsCover fl sp = true →
    ft.th.contains (g, th, sc) = true ∧ ft.tgSeen.contains (g, sc) = true ∧
    laneInMask (ft.sgSeen.getD (g, th / SIMD, sc) 0) (th % SIMD) = true
  bar : ∀ p c g th o sc fl flb part th', (if fwd then p < c ∧ c < j else j ≤ c ∧ c < p) →
    inR R p = fwd → u[p]? = some (.fence g th o sc fl) →
    (if fwd then isRel o else isAcq o) = true → flagsCover fl sp = true →
    u[c]? = some (.bar g flb part) → partAllowsTh part th = true → partAllowsTh part th' = true →
    ft.tgBar.contains (g, sc) = true ∨ ft.tgBarTh.contains (g, th', sc) = true
  sg : ∀ p c g th o sc fl fls mask l', (if fwd then p < c ∧ c < j else j ≤ c ∧ c < p) →
    inR R p = fwd → u[p]? = some (.fence g th o sc fl) →
    (if fwd then isRel o else isAcq o) = true → flagsCover fl sp = true →
    u[c]? = some (.sgBar g (th / SIMD) fls true mask) →
    laneInMask mask (th % SIMD) = true → laneInMask mask l' = true →
    laneInMask (ft.sgBar.getD (g, th / SIMD, sc) 0) l' = true

private theorem fenceInv_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft ft' : FTrack} (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft)
    (hThAt : ∀ g th o sc fl, inR R j = fwd → u[j]? = some (.fence g th o sc fl) →
      (if fwd then isRel o else isAcq o) = true → flagsCover fl sp = true →
      ft'.th.contains (g, th, sc) = true ∧ ft'.tgSeen.contains (g, sc) = true ∧
      laneInMask (ft'.sgSeen.getD (g, th / SIMD, sc) 0) (th % SIMD) = true)
    (hThMono : ∀ g th sc,
      (ft.th.contains (g, th, sc) = true ∧ ft.tgSeen.contains (g, sc) = true ∧
       laneInMask (ft.sgSeen.getD (g, th / SIMD, sc) 0) (th % SIMD) = true) →
      (ft'.th.contains (g, th, sc) = true ∧ ft'.tgSeen.contains (g, sc) = true ∧
       laneInMask (ft'.sgSeen.getD (g, th / SIMD, sc) 0) (th % SIMD) = true))
    (hBarAt : ∀ g th sc flb part th',
      ft.th.contains (g, th, sc) = true → ft.tgSeen.contains (g, sc) = true →
      u[j]? = some (.bar g flb part) → partAllowsTh part th = true → partAllowsTh part th' = true →
      ft'.tgBar.contains (g, sc) = true ∨ ft'.tgBarTh.contains (g, th', sc) = true)
    (hBarMono : ∀ g sc th',
      (ft.tgBar.contains (g, sc) = true ∨ ft.tgBarTh.contains (g, th', sc) = true) →
      (ft'.tgBar.contains (g, sc) = true ∨ ft'.tgBarTh.contains (g, th', sc) = true))
    (hSgAt : ∀ g sg sc fls mask l l',
      laneInMask (ft.sgSeen.getD (g, sg, sc) 0) l = true →
      u[j]? = some (.sgBar g sg fls true mask) → laneInMask mask l = true → laneInMask mask l' = true →
      laneInMask (ft'.sgBar.getD (g, sg, sc) 0) l' = true)
    (hSgMono : ∀ g sg sc l',
      laneInMask (ft.sgBar.getD (g, sg, sc) 0) l' = true →
      laneInMask (ft'.sgBar.getD (g, sg, sc) 0) l' = true) :
    FenceInv u sp R fwd (if fwd then j + 1 else j) ft' := by
  have hI' : ∀ {p}, (if fwd then p < j else j + 1 ≤ p) →
      (if fwd then p < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ p) := by cases fwd <;> simp
  have hB' : ∀ {p c}, (if fwd then p < c ∧ c < j else j + 1 ≤ c ∧ c < p) →
      (if fwd then p < c ∧ c < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ c ∧ c < p) := by cases fwd <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro p g th o sc fl hp hRp hup hord hfl
    by_cases heq : p = j
    · subst heq; exact hThAt g th o sc fl hRp hup hord hfl
    · exact hThMono _ _ _ (hI.th p g th o sc fl (hI' (by cases fwd <;> simp at hp ⊢ <;> omega)) hRp hup hord hfl)
  · intro p c g th o sc fl flb part th' hpc hRp hup hord hfl hcb hp1 hp2
    by_cases hceq : c = j
    · subst hceq
      have ht := hI.th p g th o sc fl (hI' (by cases fwd <;> simp at hpc ⊢ <;> omega)) hRp hup hord hfl
      exact hBarAt g th sc flb part th' ht.1 ht.2.1 hcb hp1 hp2
    · exact hBarMono _ _ _ (hI.bar p c g th o sc fl flb part th' (hB' (by cases fwd <;> simp at hpc ⊢ <;> omega)) hRp hup hord hfl hcb hp1 hp2)
  · intro p c g th o sc fl fls mask l' hpc hRp hup hord hfl hcsg hm1 hm2
    by_cases hceq : c = j
    · subst hceq
      have ht := hI.th p g th o sc fl (hI' (by cases fwd <;> simp at hpc ⊢ <;> omega)) hRp hup hord hfl
      exact hSgAt g (th / SIMD) sc fls mask (th % SIMD) l' ht.2.2 hcsg hm1 hm2
    · exact hSgMono _ _ _ _ (hI.sg p c g th o sc fl fls mask l' (hB' (by cases fwd <;> simp at hpc ⊢ <;> omega)) hRp hup hord hfl hcsg hm1 hm2)

private theorem fenceInv_addFence_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {g0 th0 fl0 : Nat} {o0 : IR.Ordering} {sc0 : SyncScope}
    (hj : u[j]? = some (.fence g0 th0 o0 sc0 fl0))
    (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft) :
    FenceInv u sp R fwd (if fwd then j + 1 else j)
      (if (if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp
       then ft.addFence g0 th0 sc0 else ft) := by
  refine fenceInv_step hI (fun g th o sc fl hRp hup hord hfl => ?_) (fun _ _ _ h => ?_)
    (fun _ _ _ _ _ _ _ _ hcb => by rw [hj] at hcb; cases hcb) (fun _ _ _ h => ?_)
    (fun _ _ _ _ _ _ _ _ hcsg => by rw [hj] at hcsg; cases hcsg) (fun _ _ _ _ h => ?_)
  · rw [hj] at hup; cases hup
    have hc : ((if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp) = true := by
      cases fwd <;> simp_all
    simp only [hc, ↓reduceIte]
    refine ⟨hs_insert_self _ _, hs_insert_self _ _, ?_⟩
    simpa [FTrack.addFence, laneInMask_mod] using
      hmOr32_self (m := ft.sgSeen) (k := (g0, th0 / SIMD, sc0)) (laneInMask_self th0)
  · by_cases hc : ((if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp) = true
    · simp only [hc, ↓reduceIte, FTrack.addFence]; exact ⟨hs_insert_mono h.1, hs_insert_mono h.2.1, hmOr32_mono h.2.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact h
  · by_cases hc : ((if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp) = true
    · simpa only [hc, ↓reduceIte, FTrack.addFence] using h
    · simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h
  · by_cases hc : ((if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp) = true
    · simpa only [hc, ↓reduceIte, FTrack.addFence] using h
    · simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h

private theorem fenceInv_bar_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {g0 fl0 : Nat} {part0 : Option (Array Bool)}
    (hj : u[j]? = some (.bar g0 fl0 part0)) (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft) :
    FenceInv u sp R fwd (if fwd then j + 1 else j) (ft.onBar g0 part0) :=
  fenceInv_step hI (fun _ _ _ _ _ _ hup => by rw [hj] at hup; cases hup)
    (fun _ _ _ h => by unfold FTrack.onBar; cases part0 <;> exact h)
    (fun _ _ _ _ _ _ h1 h2 hcb hp1 hp2 => by rw [hj] at hcb; cases hcb; exact ft_onBar_hit h1 h2 hp1 hp2)
    (fun _ _ _ h => ft_onBar_mono h)
    (fun _ _ _ _ _ _ _ _ hcsg => by rw [hj] at hcsg; cases hcsg)
    (fun _ _ _ _ h => by unfold FTrack.onBar; cases part0 <;> exact h)

private theorem fenceInv_sgBar_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {g0 sg0 fl0 : Nat} {imb0 : Bool} {mask0 : UInt32}
    (hj : u[j]? = some (.sgBar g0 sg0 fl0 imb0 mask0)) (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft) :
    FenceInv u sp R fwd (if fwd then j + 1 else j) (ft.onSgBar g0 sg0 imb0 mask0) :=
  fenceInv_step hI (fun _ _ _ _ _ _ hup => by rw [hj] at hup; cases hup)
    (fun _ _ _ h => by unfold FTrack.onSgBar; cases imb0 <;> exact h)
    (fun _ _ _ _ _ _ _ _ hcb => by rw [hj] at hcb; cases hcb)
    (fun _ _ _ h => by unfold FTrack.onSgBar; cases imb0 <;> exact h)
    (fun _ _ _ _ _ _ _ hs hcsg hm1 hm2 => by rw [hj] at hcsg; cases hcsg; exact ft_onSgBar_hit hs hm1 hm2)
    (fun _ _ _ _ h => ft_onSgBar_mono h)

private theorem fenceInv_acc_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {a : Acc} {o : IR.Ordering} {s0 : SyncScope} {rmw : Bool}
    (hj : u[j]? = some (.acc a o s0 rmw)) (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft) :
    FenceInv u sp R fwd (if fwd then j + 1 else j) ft :=
  fenceInv_step hI (fun _ _ _ _ _ _ hup => by rw [hj] at hup; cases hup) (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ hcb => by rw [hj] at hcb; cases hcb) (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ hcsg => by rw [hj] at hcsg; cases hcsg) (fun _ _ _ _ h => h)

private theorem fenceInv_ft_has {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {a : Acc} {o : IR.Ordering} {s0 : SyncScope} {rmw : Bool}
    (hj : u[j]? = some (.acc a o s0 rmw)) (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft)
    {p : Nat} {sc : SyncScope} (hRp : inR R p = fwd)
    (hint : if fwd then ExecIntraOrd u p j else ExecIntraOrd u j p)
    (g th fl : Nat) (o' : IR.Ordering) (hfp : u[p]? = some (.fence g th o' sc fl))
    (hord : (if fwd then isRel o' else isAcq o') = true) (hfl : flagsCover fl sp = true) :
    ft.has a.tg a.th sc = true := by
  unfold FTrack.has; simp only [Bool.or_eq_true]
  have hpo : (if fwd then Po u p j else Po u j p) → ft.th.contains (a.tg, a.th, sc) = true := fun h => by
    cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at h hord <;>
      (obtain ⟨hlt, _, h1, h2⟩ := h
       try (rw [hj] at h1; rw [hfp] at h2)
       try (rw [hfp] at h1; rw [hj] at h2)
       simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq] at h1 h2
       obtain ⟨e1, e2⟩ := Prod.mk.inj (h1.trans h2.symm)
       first | (rw [e1, e2]; exact (hI.th p g th o' sc fl (by simp; omega) hRp hfp hord hfl).1)
             | (rw [← e1, ← e2]; exact (hI.th p g th o' sc fl hlt hRp hfp hord hfl).1))
  have hbar : (if fwd then ExecBarOrd u p j else ExecBarOrd u j p) →
      ft.tgBar.contains (a.tg, sc) = true ∨ ft.tgBarTh.contains (a.tg, a.th, sc) = true := fun h => by
    cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at h hord <;>
      (obtain ⟨c, x, y, flb, part, h1, h2, hx, hy, hxy, hcb, hxp, hyp⟩ := h
       try (rw [hj] at hx; cases hx; rw [hfp] at hy; cases hy)
       try (rw [hfp] at hx; cases hx; rw [hj] at hy; cases hy)
       simp only [SyncItem.tg] at hxy hcb; simp only [partAllows, SyncItem.thread?] at hxp hyp
       first | (rw [hxy] at hcb ⊢; exact hI.bar p c g th o' sc fl flb part a.th ⟨by simp; omega, h2⟩ hRp hfp hord hfl hcb hyp hxp)
             | (rw [← hxy]; exact hI.bar p c g th o' sc fl flb part a.th ⟨h1, h2⟩ hRp hfp hord hfl hcb hxp hyp))
  have hsg : (if fwd then ExecSgBarOrd u p j else ExecSgBarOrd u j p) →
      laneInMask (ft.sgBar.getD (a.tg, a.th / SIMD, sc) 0) a.th = true := fun h => by
    cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at h hord <;>
      (obtain ⟨c, _, _, fls, mask, li, lk, h1, h2, hs1, hs2, hcsg, hmi, hmk⟩ := h
       try (rw [hj] at hs1; rw [hfp] at hs2)
       try (rw [hfp] at hs1; rw [hj] at hs2)
       simp only [Option.bind_some, SyncItem.simdLane?, Option.some.injEq, Prod.mk.injEq] at hs1 hs2
       first | (obtain ⟨rfl, rfl, rfl⟩ := hs2; obtain ⟨hg, hsg', hli⟩ := hs1; rw [hg, hsg', ← laneInMask_mod, hli]
                exact hI.sg p c g th o' sc fl fls mask li ⟨by simp; omega, h2⟩ hRp hfp hord hfl hcsg hmk hmi)
             | (obtain ⟨rfl, rfl, rfl⟩ := hs1; obtain ⟨hg, hsg', hlk⟩ := hs2; rw [hg, hsg', ← laneInMask_mod, hlk]
                exact hI.sg p c g th o' sc fl fls mask lk ⟨h1, h2⟩ hRp hfp hord hfl hcsg hmi hmk))
  cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hint
  · rcases hint with h | h | h
    · exact .inl (.inl (.inl (hpo h)))
    · exact (hbar h).elim (.inl ∘ .inl ∘ .inr) (.inl ∘ .inr)
    · exact .inr (hsg h)
  · rcases hint with h | h | h
    · exact .inl (.inl (.inl (hpo h)))
    · exact (hbar h).elim (.inl ∘ .inl ∘ .inr) (.inl ∘ .inr)
    · exact .inr (hsg h)

private theorem collectPubGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (j : Nat)
    (ft : FTrack) (P : Pub) (hF : FenceInv u sp R true j ft)
    (hP : ∀ p w fp sw gw tw, w < j → inR R p = true → WritesFp u w fp → OverRelease u sp p w sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw tw fp) :
    ∀ p w fp sw gw tw, inR R p = true → WritesFp u w fp → OverRelease u sp p w sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      PubHas (collectPubGo u sp R j ft P) sw gw tw fp := by
  unfold collectPubGo; split
  · rename_i hj; have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    have hP_nonAcc : (∀ a o s0 rmw, u[j]? ≠ some (.acc a o s0 rmw)) →
        ∀ p w fp sw gw tw, w < j + 1 → inR R p = true → WritesFp u w fp → OverRelease u sp p w sw →
          (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw tw fp := fun hna p w fp sw gw tw hw hRp hwr hrel hwt => by
      by_cases hweq : w = j
      · subst hweq; obtain ⟨_, _, _, _, hwu, _⟩ := hwr; exact absurd hwu (hna _ _ _ _)
      · exact hP p w fp sw gw tw (by omega) hRp hwr hrel hwt
    cases hu : u[j] with
    | fence _ _ _ _ _ | bar _ _ _ | sgBar _ _ _ _ _ =>
      rw [hu] at hget
      exact collectPubGo_sound (j + 1) _ _ (by first | exact fenceInv_addFence_step (fwd := true) hget hF | exact fenceInv_bar_step (fwd := true) hget hF | exact fenceInv_sgBar_step (fwd := true) hget hF)
        (hP_nonAcc fun _ _ _ _ h => by rw [hget] at h; cases h)
    | acc a o s0 rmw =>
      rw [hu] at hget; dsimp only; have hF' := fenceInv_acc_step (fwd := true) hget hF
      by_cases haw : a.atomic && a.write
      · simp only [haw, ↓reduceIte]
        let fp0 : Fp := (a.loc, a.size)
        let has (sc : SyncScope) : Bool := (inR R j && isRel o && s0 == sc) || ft.has a.tg a.th sc
        let P1 := if has .threadgroup then P.add .threadgroup a.tg a.th fp0 else P
        let P2 := if has .device then P1.add .device a.tg a.th fp0 else P1
        have hm1 : ∀ {sw gw tw fp}, PubHas P sw gw tw fp → PubHas P1 sw gw tw fp := fun hp => by
          dsimp only [P1]; split <;> first | exact pubHas_add_mono hp | exact hp
        have hm2 : ∀ {sw gw tw fp}, PubHas P1 sw gw tw fp → PubHas P2 sw gw tw fp := fun hp => by
          dsimp only [P2]; split <;> first | exact pubHas_add_mono hp | exact hp
        refine collectPubGo_sound (j + 1) ft P2 hF' fun p w fp sw gw tw hw hRp hwr hrel hwt => ?_
        by_cases hweq : w = j
        · subst hweq; obtain ⟨_, _, _, _, hwu, _, hloc, hsz⟩ := hwr; rw [hget] at hwu; cases hwu
          rw [hget] at hwt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hwt
          obtain ⟨rfl, rfl⟩ := hwt; have hfp : fp0 = fp := Prod.ext hloc hsz
          have hhas : has sw = true := by
            obtain ⟨_, _, _, _, hwu2, _, hcase⟩ := hrel; rw [hget] at hwu2; cases hwu2
            simp only [has, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            rcases hcase with ⟨rfl, hro, rfl⟩ | ⟨hint, g', th', o', fl', hfp', hro, hfl⟩
            · exact .inl ⟨⟨hRp, hro⟩, rfl⟩
            · exact .inr (fenceInv_ft_has (fwd := true) hget hF hRp hint g' th' fl' o' hfp' hro hfl)
          rw [← hfp]; cases sw with
          | thread => trivial
          | threadgroup => exact hm2 (by dsimp only [P1]; rw [ite_eq_left hhas]; exact pubHas_add_self ..)
          | device => dsimp only [P2]; rw [ite_eq_left hhas]; exact pubHas_add_self ..
        · exact hm2 (hm1 (hP p w fp sw gw tw (by omega) hRp hwr hrel hwt))
      · simp only [haw, Bool.false_eq_true, ↓reduceIte]
        refine collectPubGo_sound (j + 1) ft P hF' fun p w fp sw gw tw hw hRp hwr hrel hwt => ?_
        by_cases hweq : w = j
        · subst hweq; obtain ⟨_, _, _, _, hwu, hwrite, _⟩ := hwr; obtain ⟨_, _, _, _, hwu2, hat, _⟩ := hrel
          rw [hget] at hwu hwu2; cases hwu; cases hwu2; simp [hat, hwrite] at haw
        · exact hP p w fp sw gw tw (by omega) hRp hwr hrel hwt
  · intro p w fp sw gw tw hRp hwr hrel hwt
    have ⟨_, _, _, _, hwu, _⟩ := hwr; have := (Array.getElem?_eq_some_iff.mp hwu).1
    exact hP p w fp sw gw tw (by omega) hRp hwr hrel hwt
termination_by u.size - j

private theorem checkAcqGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} {P : Pub}
    (ft : FTrack) (n : Nat) (hn : n ≤ u.size) (h : checkAcqGo u sp R P ft n = true)
    (hI : FenceInv u sp R false n ft) :
    ∀ r q fp sr gr tr, r < n → inR R q = false → ReadsFp u r fp → OverAcquire u sp r q sr →
      (u[r]?.bind SyncItem.thread?) = some (gr, tr) → P.hit sr gr fp = false := by
  induction n generalizing ft with
  | zero => intro r _ _ _ _ _ hr; omega
  | succ j ih =>
    have hj : j < u.size := by omega
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    unfold checkAcqGo at h; rw [dite_eq_left hj] at h
    have hnonAcc : ∀ {ft'}, (∀ a o s0 rmw, u[j]? ≠ some (.acc a o s0 rmw)) →
        checkAcqGo u sp R P ft' j = true → FenceInv u sp R false j ft' →
        ∀ r q fp sr gr tr, r < j + 1 → inR R q = false → ReadsFp u r fp → OverAcquire u sp r q sr →
          (u[r]?.bind SyncItem.thread?) = some (gr, tr) → P.hit sr gr fp = false :=
      fun hna h' hI' r q fp sr gr tr hr hRq hrd hacq hrt => by
        by_cases hreq : r = j
        · subst hreq; obtain ⟨_, _, _, _, hru, _⟩ := hrd; exact absurd hru (hna _ _ _ _)
        · exact ih _ (by omega) h' hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt
    cases hu : u[j] with
    | fence _ _ _ _ _ | bar _ _ _ | sgBar _ _ _ _ _ =>
      rw [hu] at h hget
      exact hnonAcc (fun _ _ _ _ h => by rw [hget] at h; cases h) h
        (by first | exact fenceInv_addFence_step (fwd := false) hget hI | exact fenceInv_bar_step (fwd := false) hget hI | exact fenceInv_sgBar_step (fwd := false) hget hI)
    | acc b o s0 rmw =>
      rw [hu] at h hget; dsimp only at h; have hI' := fenceInv_acc_step (fwd := false) hget hI
      by_cases hat : b.atomic
      · simp only [hat, ↓reduceIte] at h
        let fp0 : Fp := (b.loc, b.size)
        let has (sr : SyncScope) : Bool := (!inR R j && isAcq o && s0 == sr) || ft.has b.tg b.th sr
        let hit (sr : SyncScope) : Bool := has sr && P.hit sr b.tg fp0
        have hnh : (hit .threadgroup || hit .device) = false := by cases hc : (hit .threadgroup || hit .device) <;> simp_all [fp0, has, hit]
        change (if (hit .threadgroup || hit .device) = true then false else _) = true at h
        simp only [hnh, Bool.false_eq_true, ↓reduceIte] at h
        intro r q fp sr gr tr hr hRq hrd hacq hrt
        by_cases hreq : r = j
        · subst hreq; obtain ⟨_, _, _, _, hru, _, hloc, hsz⟩ := hrd; rw [hget] at hru; cases hru
          rw [hget] at hrt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hrt
          obtain ⟨rfl, rfl⟩ := hrt; have hfp : fp0 = fp := Prod.ext hloc hsz
          have hhas : has sr = true := by
            obtain ⟨_, _, _, _, hru2, _, hcase⟩ := hacq; rw [hget] at hru2; cases hru2
            simp only [has, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            rcases hcase with ⟨rfl, hao, rfl⟩ | ⟨hint, g', th', o', fl', hfq, hao, hfl⟩
            · exact .inl ⟨⟨by simp [hRq], hao⟩, rfl⟩
            · exact .inr (fenceInv_ft_has (fwd := false) hget hI hRq hint g' th' fl' o' hfq hao hfl)
          cases hph : P.hit sr b.tg fp
          · rfl
          · have hhs : hit sr = true := by simp [hit, hhas, hfp, hph]
            cases sr <;> simp_all [Pub.hit]
        · exact ih ft (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt
      · simp only [hat, Bool.false_eq_true, ↓reduceIte] at h
        intro r q fp sr gr tr hr hRq hrd hacq hrt
        by_cases hreq : r = j
        · subst hreq; obtain ⟨_, _, _, _, hru2, hat2, _⟩ := hacq; rw [hget] at hru2; cases hru2; exact absurd hat2 hat
        · exact ih ft (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt

theorem checkOverSwB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool}
    (h : checkOverSwB u sp R = true) : ∀ p q, inR R p = true → OverSw u sp p q → inR R q = true := by
  unfold checkOverSwB at h; dsimp only at h
  obtain ⟨hrmwCl, hacqB⟩ := Bool.and_eq_true _ _ |>.mp h
  let P := propRmwPub u (collectPubGo u sp R 0 {} {})
  have hPub0 := collectPubGo_sound (u := u) (sp := sp) (R := R) 0 {} {}
    ⟨fun _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ _ _ _ _ h0 => absurd h0.2 (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ _ _ _ _ h0 => absurd h0.2 (Nat.not_lt_zero _)⟩
    (fun _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _))
  obtain ⟨hRmw, hPoLoc⟩ := checkRmwClosedB_sound hrmwCl
  have hPubSeq : ∀ p w fp sw gw tw, inR R p = true → OverReleaseSeq u sp p w fp sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw tw fp := by
    intro p w fp sw gw tw hRp hseq hwt
    induction hseq generalizing gw tw with
    | head hwr hrel => exact pubHas_propRmwPub_mono (hPub0 _ _ _ _ _ _ hRp hwr hrel hwt)
    | rmw _ hrmwAt h1 h2 hi1 hi2 ih =>
      rw [h2] at hwt; cases hwt; exact hRmw _ _ _ _ _ hrmwAt h2 (pubHit_of_pubHas (ih _ _ h1) hi1 hi2)
    | @poLoc w1 w2 fp sw1 sw2 g1 t1 g2 t2 _ hpo haw h1 h2 hi1 hi2 ih =>
      have hp1 := ih g1 t1 h1
      obtain ⟨_, _, hp1t, hp2t⟩ := hpo; rw [h1] at hp1t; rw [h2] at hp2t
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hp1t.trans hp2t.symm))
      rw [h2] at hwt; cases hwt
      have htgth : P.tg.contains (fp, g1) = true ∧ P.th.contains (fp, g1, t1) = true := by
        cases sw1 with
        | thread => simp [SyncScope.includes] at hi1
        | threadgroup => exact hp1
        | device => exact ⟨hp1.2.1, hp1.2.2⟩
      exact hPoLoc w2 fp sw2 g1 t1 haw h2 htgth.1 htgth.2
  have hBwd : FenceInv u sp R false u.size {} :=
    ⟨fun _ _ _ _ _ _ hq _ huq _ _ => by simp at hq; have := (Array.getElem?_eq_some_iff.mp huq).1; omega,
     fun _ _ _ _ _ _ _ _ _ _ hcj _ huq _ _ _ _ _ => by simp at hcj; have := (Array.getElem?_eq_some_iff.mp huq).1; omega,
     fun _ _ _ _ _ _ _ _ _ _ hcj _ huq _ _ _ _ _ => by simp at hcj; have := (Array.getElem?_eq_some_iff.mp huq).1; omega⟩
  have hAcq := checkAcqGo_sound {} u.size (Nat.le_refl _) hacqB hBwd
  intro p q hRp hsw; cases hRq : inR R q
  · obtain ⟨w, r, fp, sw, sr, gw, tw, gr, tr, hrd, hseq, hacq, hwt, hrt, hisw, hisr⟩ := hsw
    have hhit := pubHit_of_pubHas (hPubSeq p w fp sw gw tw hRp hseq hwt) hisw hisr
    have ⟨_, _, _, _, hru, _⟩ := hrd
    have hno := hAcq r q fp sr gr tr (Array.getElem?_eq_some_iff.mp hru).1 hRq hrd hacq hrt
    rw [hhit] at hno; cases hno
  · rfl

theorem checkCutB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} {i k : Nat}
    (h : checkCutB u sp R i k = true) : ¬ OverHb u sp i k := by
  unfold checkCutB at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hi, hk⟩, hpo⟩, hbar⟩, hsg⟩, hsw⟩ := h
  exact not_overHb_of_closed hi hk (checkPoB_sound hpo) (checkBarB_sound hbar) (checkSgBarB_sound hsg) (checkOverSwB_sound hsw)

/-! ## Race predicate, write-write check, and verified judge -/

theorem sameSimdAtomicConflict_not_racySyncB {u : Array SyncItem} {i k : Nat} {x : Loc}
    (h : sameSimdAtomicConflict u i k x = true) : racySyncB u i k x = false := by
  unfold sameSimdAtomicConflict at h; unfold racySyncB; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; simp [h.1.1.2, h.2]
  · simp at h

theorem judgeSync_confirmed {u : Array SyncItem} {whole : Bool} {c : Claim} {p : Pair}
    (h : judgeSync u whole c = .confirmed p) :
    racySyncB u p.i p.k p.x = true ∧ wwSyncOK u whole p.i p.k p.x = true ∧
      (p.mine = p.i ∨ p.mine = p.k) ∧ atClaimSync u c p.mine = true ∧
      ¬ OverHb u p.x.space p.i p.k ∧ ¬ OverHb u p.x.space p.k p.i := by
  unfold judgeSync at h
  repeat' (first | contradiction | (split at h))
  rename_i hc; cases h
  simp only [checkPairSyncB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hr, hw⟩, hm⟩, ha⟩, hc1⟩, hc2⟩ := hc
  exact ⟨hr, hw, hm, ha, checkCutB_sound hc1, checkCutB_sound hc2⟩

theorem judgeSync_sound {u : Array SyncItem} {whole : Bool} {c : Claim} {p : Pair}
    {rf : Nat → Nat → Loc → Prop} (h : judgeSync u whole c = .confirmed p) (hrf : ValidRf u rf) :
    SyncDataRace u rf p.i p.k p.x := by
  obtain ⟨hracy, _, _, _, hnik, hnki⟩ := judgeSync_confirmed h
  unfold racySyncB at hracy; split at hracy
  · rename_i a o sc rmw b o' sc' rmw' hi hk
    simp only [conflictBase, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hracy
    obtain ⟨⟨⟨⟨⟨_, hax⟩, hbx⟩, hw⟩, hat⟩, _⟩ := hracy
    exact ⟨a, b, o, o', sc, sc', rmw, rmw', hi, hk, hax, hbx, hw, hat,
      fun hhb => hnik (syncHb_le_overHb hrf hhb), fun hhb => hnki (syncHb_le_overHb hrf hhb)⟩
  · simp at hracy

end AIRLean.Check.SyncRace
