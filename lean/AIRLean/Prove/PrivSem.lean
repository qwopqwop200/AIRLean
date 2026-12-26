import AIRLean.Prove.DagSem
import AIRLean.Prove.Exec
import AIRLean.Prove.GroupLink
import AIRLean.Prove.ProofUtil

/-!
# Soundness lemmas for private memory (`SPriv`), pointer `icmp`, and `memcpy`/`memset`

Links `Prove`'s symbolic private memory (`SPriv`), call-frame alloc lists, pointer comparisons
(`ptrAddr`), and bulk memory ops (`memset`/`memcpy`) to `Sem.Concrete` and `Sem.Mem`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

theorem nat_foldM_ok {α : Type} (n : Nat) (f : (i : Nat) → i < n → α → R α)
    (P : Nat → α → Prop)
    (hstep : ∀ i (hi : i < n) a, P i a → ∃ a', f i hi a = .ok a' ∧ P (i + 1) a')
    (a0 : α) (h0 : P 0 a0) : ∃ a', n.foldM f a0 = .ok a' ∧ P n a' := by
  have go : ∀ (L : (j : Nat) → j ≤ n → α → R α),
      (∀ h a, L 0 h a = .ok a) →
      (∀ j (h : j + 1 ≤ n) a, L (j + 1) h a = f (n - j - 1) (by omega) a >>= L j (by omega)) →
      ∀ j (hj : j ≤ n) a, P (n - j) a → ∃ a', L j hj a = .ok a' ∧ P n a' := by
    intro L h0L hsL j
    induction j with
    | zero => intro hj a ha; exact ⟨a, h0L hj a, by simpa using ha⟩
    | succ j ih =>
      intro hj a ha
      obtain ⟨a1, h1, hp1⟩ := hstep (n - j - 1) (by omega) a ((by omega : n - j - 1 = n - (j + 1)) ▸ ha)
      obtain ⟨a', h2, hp2⟩ := ih (by omega) a1 ((by omega : n - j - 1 + 1 = n - j) ▸ hp1)
      exact ⟨a', by rw [hsL j hj a, h1]; exact h2, hp2⟩
  exact go _ (fun _ _ => rfl) (fun _ _ _ => rfl) n (Nat.le_refl n) a0 (by simpa using h0)

/-! ## Private memory invariant -/

/-- A symbolic private allocation `sa` matches concrete allocation `a` under `V`: same size and
liveness, and every byte offset in `sa.init` has the matching byte value and `stInit` state (so
reads of initialised offsets never hit `stUninit`, `stPoison`, or `stUndef`). -/
def AllocOK (V : Nat → PBV) (sa : SAlloc) (a : Sem.Alloc) : Prop :=
  a.kind = .alloca ∧ a.as = 0 ∧ a.data.size = sa.size ∧ a.live = sa.live ∧
  (∀ j < sa.size, j ∈ sa.init →
    (a.data.get! j).toNat = ((sa.bytes.getD j (.imm 0)).val V 8).toNat ∧
    a.state.get! j = stInit)

theorem stInit_clean : stInit ≠ stPoison ∧ stInit ≠ stUndef := ⟨by decide, by decide⟩

/-- Symbolic private memory `sp` matches `Concrete.Priv` `pm` under `V`. -/
def PrivOK (V : Nat → PBV) (sp : SPriv) (pm : Concrete.Priv) : Prop :=
  pm.base = sp.base ∧ firstId ≤ sp.base ∧
  pm.mem.allocs.size = sp.allocs.size ∧
  ∀ i (h1 : i < sp.allocs.size) (h2 : i < pm.mem.allocs.size),
    AllocOK V sp.allocs[i] pm.mem.allocs[i]

/-- Frame alloca id list matches concrete frame `allocs : List Val`. -/
def AllocsOK : List Nat → List Val → Prop
  | [], [] => True
  | a :: as, .ptr 0 ⟨a', 0⟩ :: vs => a = a' ∧ AllocsOK as vs
  | _, _ => False

theorem privOK_empty (V : Nat → PBV) {base : Nat} (hb : firstId ≤ base) :
    PrivOK V { base } { base } :=
  ⟨rfl, hb, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩

/-- `pm.loc` on a valid private allocation id `al`. -/
theorem priv_loc_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al : Nat} {off : Int} (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size) :
    pm.loc ⟨al, off⟩ = .ok ⟨al - sp.base + firstId, off⟩ := by
  obtain ⟨hb, hfid, hsz, _⟩ := hp
  simp only [Concrete.Priv.loc, show ¬ al < firstId by omega, ↓reduceIte, hb, hsz, hlo, hhi,
    and_self, pure, Except.pure]

theorem priv_loc_lt_firstId {pm : Concrete.Priv} {al : Nat} {off : Int} (h : al < firstId) :
    pm.loc ⟨al, off⟩ = .ok ⟨al, off⟩ := by
  simp [Concrete.Priv.loc, h, pure, Except.pure]

theorem mem_get?_priv {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al : Nat} (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size) :
    pm.mem.get? (al - sp.base + firstId) = some (pm.mem.allocs[al - sp.base]'(by rw [hp.2.2.1]; omega)) := by
  have hk : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; omega
  simp only [Mem.get?, show ¬ (al - sp.base + firstId < firstId) by omega, ↓reduceIte,
    Nat.add_sub_cancel, Array.getElem?_eq_getElem hk]

theorem mem_access_priv {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al o n : Nat} {w : Bool} (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size) :
    pm.mem.access ⟨al - sp.base + firstId, (o : Int)⟩ n w = .ok (al - sp.base, o) := by
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have ha := hp.2.2.2 (al - sp.base) hk1 (by rw [hp.2.2.1]; exact hk1)
  have hcond : (0 : Int) ≤ (o : Int) ∧ (o : Int) + (n : Int) ≤ (sp.allocs[al - sp.base].size : Int) := by omega
  simp only [Mem.access, show ¬ (al - sp.base + firstId = 0) by simp [firstId], ↓reduceIte,
    mem_get?_priv hp hlo hhi, Alloc.size, ha.2.2.1, ha.2.2.2.1, hlv, Bool.not_true,
    Bool.false_eq_true, Nat.add_sub_cancel, hcond, and_self, Int.toNat_natCast, pure, Except.pure]

/-! ## Single-slot `PrivOK` update combinator -/

private theorem privOK_update_slot {V : Nat → PBV} {sp sp' : SPriv} {pm pm' : Concrete.Priv}
    (hp : PrivOK V sp pm) (idx : Nat) (hbase : sp'.base = sp.base) (hpbase : pm'.base = pm.base)
    (hszS : sp'.allocs.size = sp.allocs.size) (hszP : pm'.mem.allocs.size = pm.mem.allocs.size)
    (hidx : ∀ (h1 : idx < sp'.allocs.size) (h2 : idx < pm'.mem.allocs.size),
      AllocOK V sp'.allocs[idx] pm'.mem.allocs[idx])
    (hoth : ∀ i (h1 : i < sp'.allocs.size) (h2 : i < pm'.mem.allocs.size), i ≠ idx →
      sp'.allocs[i] = sp.allocs[i]'(hszS ▸ h1) ∧ pm'.mem.allocs[i] = pm.mem.allocs[i]'(hszP ▸ h2)) :
    PrivOK V sp' pm' := by
  obtain ⟨hb, hfid, hsz, hall⟩ := hp
  refine ⟨by omega, by omega, by omega, fun i h1 h2 => ?_⟩
  by_cases hi : i = idx
  · subst hi; exact hidx h1 h2
  · obtain ⟨hs, hp'⟩ := hoth i h1 h2 hi
    rw [hs, hp']; exact hall i (hszS ▸ h1) (hszP ▸ h2)

private theorem array_set!_double {α : Type} [Inhabited α] (xs : Array α) (k : Nat) (x : α)
    (hk : k < xs.size) : (xs.set! k default).set! k x = xs.set! k x := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_set!] at h1 h2
    simp only [Array.set!_eq_setIfInBounds]
    by_cases hi : i = k
    · subst hi; simp [Array.getElem_setIfInBounds_self]
    · simp [Array.getElem_setIfInBounds_ne, h1, Ne.symm hi]

/-! ## `alloca`, `free`, and `llvm.lifetime` on `Priv` -/

/-- `Concrete.ops.alloca` matches `SPriv.alloc`. -/
theorem priv_alloc_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {L : Layout} {ftz : Bool} {ty : Ty} {info : Info} {n : Nat} {al : Option Nat}
    (hi : L.info ty = .ok info) (hmax : sp.allocs.size < Concrete.privMax) :
    (Concrete.ops L ftz).alloca pm ty n al =
      .ok ({ pm with mem := (pm.mem.alloc .alloca 0 (info.alloc * n)).1 },
           .ptr 0 ⟨(sp.alloc (info.alloc * n)).2, 0⟩) ∧
    PrivOK V (sp.alloc (info.alloc * n)).1
      { pm with mem := (pm.mem.alloc .alloca 0 (info.alloc * n)).1 } := by
  obtain ⟨hb, hfid, hsz, hall⟩ := hp
  constructor
  · have heq : firstId + pm.mem.allocs.size - firstId + pm.base = sp.base + sp.allocs.size := by omega
    simp only [Concrete.ops, hi, bind, Except.bind, show ¬ pm.mem.allocs.size ≥ Concrete.privMax by omega,
      ↓reduceIte, Mem.alloc, SPriv.alloc, pure, Except.pure, heq]
  · refine ⟨hb, hfid, by simp [SPriv.alloc, Mem.alloc, hsz], fun i h1 h2 => ?_⟩
    simp only [SPriv.alloc, Mem.alloc, Array.size_push] at h1 h2
    by_cases hilt : i < sp.allocs.size
    · simp only [SPriv.alloc, Mem.alloc, Array.getElem_push_lt hilt, Array.getElem_push_lt (by omega : i < pm.mem.allocs.size)]
      exact hall i hilt (by omega)
    · have hieq : i = sp.allocs.size := by omega
      subst hieq
      simp only [SPriv.alloc, Mem.alloc, Array.getElem_push_eq]
      have h2' : pm.mem.allocs.size < (pm.mem.allocs.push ⟨.alloca, 0, zeros (info.alloc * n), zeros (info.alloc * n), true, "", rfl⟩).size := by simp
      have heq' : (pm.mem.allocs.push ⟨.alloca, 0, zeros (info.alloc * n), zeros (info.alloc * n), true, "", rfl⟩)[sp.allocs.size]'(by simp [hsz]) =
          ⟨.alloca, 0, zeros (info.alloc * n), zeros (info.alloc * n), true, "", rfl⟩ := by
        simpa [hsz] using Array.getElem_push_eq (xs := pm.mem.allocs)
          (x := ⟨.alloca, 0, zeros (info.alloc * n), zeros (info.alloc * n), true, "", rfl⟩)
      rw [heq']
      exact ⟨rfl, rfl, by simp [zeros, ByteArray.size], rfl, fun _ _ hm => absurd hm Std.HashSet.not_mem_empty⟩

private theorem priv_setLive_false_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al : Nat} (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size) :
    PrivOK V (sp.setLive al false)
      { pm with mem := { allocs := pm.mem.allocs.modify (al - sp.base) (fun a => { a with live := false }) } } := by
  simp only [SPriv.setLive, hlo, hhi, and_self, ↓reduceIte]
  refine privOK_update_slot hp (al - sp.base) rfl rfl (by simp) (by simp) (fun h1 h2 => ?_) (fun i h1 h2 hne => ?_)
  · simp only [Array.size_modify] at h1 h2
    have ha := hp.2.2.2 (al - sp.base) h1 h2
    simp only [Array.getElem_modify, ↓reduceIte]
    exact ⟨ha.1, ha.2.1, ha.2.2.1, rfl, ha.2.2.2.2⟩
  · simp [Array.getElem_modify, show ¬ (al - sp.base = i) from Ne.symm hne]

/-- `Concrete.ops.free` on a private allocation id `al` matches `SPriv.setLive sp al false`. -/
theorem priv_free_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (ftz : Bool) (al : Nat) :
    PrivOK V (sp.setLive al false) ((Concrete.ops L ftz).free pm (.ptr 0 ⟨al, 0⟩)) := by
  obtain ⟨hb, hfid, hsz, hall⟩ := hp
  by_cases hr : sp.base ≤ al ∧ al < sp.base + sp.allocs.size
  · simp only [Concrete.ops, priv_loc_ok (off := 0) ⟨hb, hfid, hsz, hall⟩ hr.1 hr.2, Mem.kill,
      show ¬ (al - sp.base + firstId < firstId) by omega, ↓reduceIte, Nat.add_sub_cancel]
    exact priv_setLive_false_ok ⟨hb, hfid, hsz, hall⟩ hr.1 hr.2
  · simp only [SPriv.setLive, hr, ↓reduceIte, Concrete.ops, Concrete.Priv.loc]
    by_cases hlt : al < firstId
    · simp [hlt, Mem.kill, pure, Except.pure]; exact ⟨hb, hfid, hsz, hall⟩
    · simp [hlt, show ¬ (pm.base ≤ al ∧ al < pm.base + pm.mem.allocs.size) by omega, Concrete.unsup]
      exact ⟨hb, hfid, hsz, hall⟩

/-- Folding `free` across a frame's `allocs` matches folding `SPriv.setLive _ _ false`. -/
theorem priv_free_fold_ok {V : Nat → PBV} (L : Layout) (ftz : Bool) :
    ∀ {als : List Nat} {vals : List Val} {sp : SPriv} {pm : Concrete.Priv},
    AllocsOK als vals → PrivOK V sp pm →
    PrivOK V (als.foldl (fun sp al => sp.setLive al false) sp)
      (vals.foldl (Concrete.ops L ftz).free pm)
  | [], [], _, _, _, hp => hp
  | a :: as, .ptr 0 ⟨a', 0⟩ :: vs, sp, pm, ⟨heq, hrest⟩, hp => by
    subst heq; exact priv_free_fold_ok L ftz (als := as) (vals := vs) hrest (priv_free_ok hp L ftz a)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, .ptr 0 ⟨_, .ofNat (_ + 1)⟩ :: _, _, _, h, _
  | _ :: _, .ptr 0 ⟨_, .negSucc _⟩ :: _, _, _, h, _
  | _ :: _, .ptr (_ + 1) _ :: _, _, _, h, _
  | _ :: _, .int _ _ :: _, _, _, h, _ | _ :: _, .wide _ _ _ :: _, _, _, h, _
  | _ :: _, .flt _ _ :: _, _, _, h, _ | _ :: _, .vec _ :: _, _, _, h, _
  | _ :: _, .agg _ :: _, _, _, h, _ | _ :: _, .undef _ :: _, _, _, h, _
  | _ :: _, .poison _ :: _, _, _, h, _ => h.elim

private theorem mem_foldl_erase_range (off : Nat) :
    ∀ (n : Nat) (s : Std.HashSet Nat) (j : Nat),
    j ∈ (List.range n).foldl (fun (acc : Std.HashSet Nat) i => acc.erase (off + i)) s ↔
      (j < off ∨ off + n ≤ j) ∧ j ∈ s
  | 0, s, j => by simp only [List.range_zero, List.foldl_nil]; exact ⟨fun h => ⟨by omega, h⟩, (·.2)⟩
  | n + 1, s, j => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.HashSet.mem_erase, mem_foldl_erase_range off n s j]
    by_cases h : off + n = j
    · subst h; simp only [beq_self_eq_true, Bool.true_eq_false, false_and, false_iff, not_and]; omega
    · simp only [beq_eq_false_iff_ne.mpr h, true_and]; constructor <;> intro ⟨_, hm⟩ <;> exact ⟨by omega, hm⟩

private theorem getD_foldl_erase_range (off : Nat) :
    ∀ (n : Nat) (m : Std.HashMap Nat Arg) (j : Nat),
    (j < off ∨ off + n ≤ j) →
    ((List.range n).foldl (fun (acc : Std.HashMap Nat Arg) i => acc.erase (off + i)) m).getD j (.imm 0) =
      m.getD j (.imm 0)
  | 0, _, _, _ => rfl
  | n + 1, m, j, hord => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.HashMap.getD_erase, beq_eq_false_iff_ne.mpr (by omega)]
    exact getD_foldl_erase_range off n m j (by omega)

/-- `Concrete.lifetime` on a private allocation matches `SPriv.setLive` (for `.end` or
out-of-range `.start`) and `SPriv.startLife` (for in-range `.start`). -/
theorem priv_lifetime_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {start : Bool} {sz : UInt64} {al : Nat} {off : Int}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hstart : start = true → 0 ≤ off) :
    ∃ m', Concrete.lifetime pm.mem start sz ⟨al - sp.base + firstId, off⟩ = .ok m' ∧
      PrivOK V
        (if !start then sp.setLive al false
         else
           let sa := sp.allocs[al - sp.base]!
           let n : Int := if sz ≥ 0x8000000000000000 then (sa.size : Int) - off else sz.toNat
           if off + n ≤ sa.size then sp.startLife al off.toNat n.toNat
           else sp.setLive al true)
        { pm with mem := m' } := by
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  unfold Concrete.lifetime
  rw [mem_get?_priv hp hlo hhi]; dsimp only
  rw [show (pm.mem.allocs[al - sp.base].kind != AllocKind.alloca) = false by rw [ha.1]; rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  cases start with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, pure, Except.pure]
    exact ⟨_, rfl, priv_setLive_false_ok hp hlo hhi⟩
  | true =>
    have h0 : 0 ≤ off := hstart rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let a := pm.mem.allocs[al - sp.base]
    have ha_eq : pm.mem.allocs[al - sp.base]! = a := getElem!_pos pm.mem.allocs (al - sp.base) hk2
    have hsa_eq : sp.allocs[al - sp.base]! = sp.allocs[al - sp.base] := getElem!_pos sp.allocs (al - sp.base) hk1
    have hasz : a.size = sp.allocs[al - sp.base].size := ha.2.2.1
    have setBytes_ok : ∀ (g : ByteArray → ByteArray) (f : SAlloc → SAlloc)
        (hg_sz : (g a.state).size = a.data.size) (hf_sz : (f sp.allocs[al - sp.base]).size = sp.allocs[al - sp.base].size)
        (hf_lv : (f sp.allocs[al - sp.base]).live = true)
        (hinv : ∀ j < sp.allocs[al - sp.base].size, j ∈ (f sp.allocs[al - sp.base]).init →
          (a.data.get! j).toNat = (((f sp.allocs[al - sp.base]).bytes.getD j (.imm 0)).val V 8).toNat ∧
          (g a.state).get! j = stInit),
        ∃ m', Concrete.setBytes pm.mem (al - sp.base) id g (some true) = .ok m' ∧
          PrivOK V { sp with allocs := sp.allocs.modify (al - sp.base) f } { pm with mem := m' } := by
      intro g f hg_sz hf_sz hf_lv hinv
      unfold Concrete.setBytes; rw [ha_eq]
      cases hca : a with
      | mk kind sp' data state lv name wf =>
        simp only [hca] at hg_sz hinv
        simp only [id_eq, Option.getD_some, hg_sz, ↓reduceDIte, pure, Except.pure]
        rw [array_set!_double _ _ _ hk2]
        refine ⟨_, rfl, privOK_update_slot hp (al - sp.base) rfl rfl (by simp) (by simp) (fun h1 h2 => ?_) (fun i h1 h2 hne => ?_)⟩
        · simp only [Array.getElem_modify, ↓reduceIte, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]
          have h1' : a.kind = .alloca := ha.1
          have h2' : a.as = 0 := ha.2.1
          have h3' : a.data.size = sp.allocs[al - sp.base].size := ha.2.2.1
          rw [hca] at h1' h2' h3'
          exact ⟨h1', h2', by rw [h3', hf_sz], hf_lv.symm, fun j hj hmem => hinv j (hf_sz ▸ hj) hmem⟩
        · simp [Array.getElem_modify, show ¬ (al - sp.base = i) from Ne.symm hne,
            Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_ne (by simpa using h2) (Ne.symm hne)]
    let n : Int := if sz ≥ 0x8000000000000000 then (a.size : Int) - off else sz.toNat
    have hn_eq : (if sz ≥ 0x8000000000000000 then ((sp.allocs[al - sp.base]!).size : Int) - off else (sz.toNat : Int)) = n := by
      simp only [n, hsa_eq, hasz]
    change ∃ m', (if 0 ≤ off ∧ off + n ≤ (a.size : Int) then
        Concrete.setBytes pm.mem (al - sp.base) id (fun s => fill s off.toNat stUninit n.toNat) (some true)
      else Concrete.setBytes pm.mem (al - sp.base) id id (some true)) = .ok m' ∧ _
    rw [hn_eq, hsa_eq, ← hasz]
    by_cases hle : off + n ≤ (a.size : Int)
    · have hcond : 0 ≤ off ∧ off + n ≤ (a.size : Int) := ⟨h0, hle⟩
      simp only [hcond, hle, ↓reduceIte, SPriv.startLife, hlo, hhi, and_self]
      refine setBytes_ok (fun s => fill s off.toNat stUninit n.toNat)
        (fun sa =>
          let bytes := (List.range n.toNat).foldl (fun (m : Std.HashMap Nat Arg) i => m.erase (off.toNat + i)) sa.bytes
          let init := (List.range n.toNat).foldl (fun (s : Std.HashSet Nat) i => s.erase (off.toNat + i)) sa.init
          { sa with live := true, bytes, init })
        (by rw [size_fill]; exact a.wf) rfl rfl fun j hj hmem => ?_
      obtain ⟨hord, hmem0⟩ := (mem_foldl_erase_range off.toNat n.toNat sp.allocs[al - sp.base].init j).mp hmem
      rw [getD_foldl_erase_range off.toNat n.toNat sp.allocs[al - sp.base].bytes j hord, get!_fill,
        ite_eq_right (by omega)]
      exact ha.2.2.2.2 j hj hmem0
    · simp only [hle, and_false, ↓reduceIte, SPriv.setLive, hlo, hhi, and_self]
      exact setBytes_ok id (fun sa => { sa with live := true }) a.wf rfl rfl ha.2.2.2.2

/-! ## Pointer `icmp` (`ptrAddr` and `Concrete.pcmp`) -/

private theorem ult_of_holds {V : Nat → PBV} {a : Arg} {k : Nat} (hk : k < 2 ^ 64)
    (h : ((({ op := .ult, w := 1, aw := 64, a, b := .imm k } : Node).sem 0 (fun _ => 0) V).getLsbD 0) = true) :
    (a.val V 64).toNat < k := by
  change (BitVec.ofBool ((a.val V 64).ult (BitVec.ofNat 64 k))).getLsbD 0 = true at h
  by_cases hlt : (a.val V 64).toNat < k
  · exact hlt
  · have hnb : (a.val V 64).ult (BitVec.ofNat 64 k) = false := by
      simp [BitVec.ult, Nat.mod_eq_of_lt hk, hlt]
    rw [hnb] at h; simp at h

private theorem liftD_sm_ok {f : Dag → Dag × Arg} {r : Arg} {s s' : SS}
    (h : (liftD f).run s = .ok (r, s')) : f s.dag = (s'.dag, r) ∧ s'.obls = s.obls := by
  have hm := ProofUtil.stateExcept_modifyGet_ok h
  dsimp only at hm
  cases hc : f s.dag with | mk d1 r1 => rw [hc] at hm; cases hm; exact ⟨rfl, rfl⟩

private theorem oblige_sm_ok {a : Arg} {why : String} {u : Unit} {s s' : SS}
    (h : (oblige a why).run s = .ok (u, s')) :
    s'.dag = s.dag ∧ (∀ o ∈ s.obls, o ∈ s'.obls) ∧
    (∀ V, (∀ o ∈ s'.obls, holds V o.1) → holds V a) := by
  simp only [oblige] at h; split at h
  · obtain ⟨-, rfl⟩ := ProofUtil.stateExcept_pure_ok h
    exact ⟨rfl, fun _ ho => ho, fun _ _ => by simp [holds, Arg.val]⟩
  · obtain rfl := ProofUtil.stateExcept_modify_ok h
    exact ⟨rfl, fun _ ho => Array.mem_push.mpr (.inl ho), fun _ h => h _ Array.mem_push_self⟩

private theorem toAddr_zero (off : Arg) (V : Nat → PBV) (hlt48 : (off.val V 64).toNat < 2 ^ 48) :
    Ptr.toAddr? ⟨0, (off.val V 64).toInt⟩ = some (u64 (off.val V 64)) := by
  have htoInt : (off.val V 64).toInt = ((off.val V 64).toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  unfold Ptr.toAddr?; dsimp only
  rw [ite_eq_left rfl, ite_eq_left (by omega)]
  congr 1; rw [htoInt, Int.toNat_natCast]
  exact UInt64.toNat_inj.mp (by rw [Int.u64, UInt64.toNat_ofNat'])

private theorem toAddr_nonzero (al : Nat) (off sh1 a1 : Arg) (V : Nat → PBV)
    (hne0' : al ≠ 0) (hfid : firstId ≤ al ∧ al < 2 ^ 24)
    (hsh_lt : (sh1.val V 64).toNat < 2 ^ 40)
    (hshv : sh1.val V 64 = ({ op := .add, w := 64, a := off, b := .imm (2 ^ 39) } : Node).sem 0 (fun _ => 0) V)
    (haddv : a1.val V 64 = ({ op := .add, w := 64, a := .imm (al * 2 ^ 40), b := sh1 } : Node).sem 0 (fun _ => 0) V) :
    Ptr.toAddr? ⟨al, (off.val V 64).toInt⟩ = some (u64 (a1.val V 64)) := by
  have hsh_nat : (sh1.val V 64).toNat = ((off.val V 64).toNat + 2 ^ 39) % 2 ^ 64 := by
    have hsem : ({ op := .add, w := 64, a := off, b := .imm (2 ^ 39) } : Node).sem 0 (fun _ => 0) V =
        off.val V 64 + BitVec.ofNat 64 (2 ^ 39) := rfl
    rw [hshv, hsem, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  have hoff_lt := (off.val V 64).isLt
  have htoInt := BitVec.toInt_eq_toNat_cond (off.val V 64)
  have hwin : -(2 ^ 39 : Int) ≤ (off.val V 64).toInt ∧ (off.val V 64).toInt < 2 ^ 39 ∧
      (2 ^ 39 + (off.val V 64).toInt).toNat = (sh1.val V 64).toNat := by
    by_cases hsign : 2 * (off.val V 64).toNat < 2 ^ 64
    · rw [ite_eq_left hsign] at htoInt; omega
    · rw [ite_eq_right hsign] at htoInt; omega
  unfold Ptr.toAddr?; dsimp only
  rw [ite_eq_right hne0', ite_eq_left ⟨hfid.1, hfid.2, hwin.1, hwin.2.1⟩]
  congr 1; rw [hwin.2.2]
  apply UInt64.toNat_inj.mp
  rw [Int.u64, haddv]
  have hsem : ({ op := .add, w := 64, a := .imm (al * 2 ^ 40), b := sh1 } : Node).sem 0 (fun _ => 0) V =
      BitVec.ofNat 64 (al * 2 ^ 40) + sh1.val V 64 := rfl
  rw [hsem, UInt64.toNat_ofNat', UInt64.toNat_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat]
  have h64 : 2 ^ 24 * 2 ^ 40 = 2 ^ 64 := by rw [← Nat.pow_add]
  have hprod_lt : al * 2 ^ 40 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hfid.2 (Nat.two_pow_pos 40)) (Nat.le_of_eq h64)
  rw [Nat.mod_eq_of_lt hprod_lt, Nat.mod_mod]

/-- `ptrAddr` produces the 64-bit `Ptr.toAddr?` encoding whenever its window obligation holds. -/
theorem ptrAddr_ok {al : Nat} {off a : Arg} {s s' : SS} {m0 : Loc → UInt8}
    (h : (ptrAddr al off).run s = .ok (a, s')) :
    s.dag.Sub s'.dag ∧ (∀ o ∈ s.obls, o ∈ s'.obls) ∧
    ∀ V mf, s'.dag.Cons V m0 mf → (∀ o ∈ s'.obls, holds V o.1) →
      Ptr.toAddr? ⟨al, (off.val V 64).toInt⟩ = some (u64 (a.val V 64)) := by
  unfold ptrAddr at h
  split at h
  · rename_i hal0
    have hal0' : al = 0 := by simpa using hal0
    subst hal0'
    obtain ⟨c, s1, hc, hrest⟩ := ProofUtil.stateExcept_bind_ok h
    obtain ⟨_, s2, hob, hret⟩ := ProofUtil.stateExcept_bind_ok hrest
    obtain ⟨rfl, rfl⟩ := ProofUtil.stateExcept_pure_ok hret
    obtain ⟨hcmp, ho1⟩ := liftD_sm_ok hc
    obtain ⟨s_cmp, v_cmp⟩ := cmp_val (by decide) hcmp
    obtain ⟨hd2, ho2, hhold⟩ := oblige_sm_ok hob
    refine ⟨hd2 ▸ s_cmp, fun o ho => ho2 o (ho1 ▸ ho), fun V mf hV hobl => ?_⟩
    have hvc1 : holds V c := hhold V hobl
    rw [holds, v_cmp V m0 mf (hd2 ▸ hV)] at hvc1
    exact toAddr_zero a V (ult_of_holds (by omega) hvc1)
  · split at h
    · rename_i hne0 hrange
      obtain ⟨sh, s1, hsh, hrest⟩ := ProofUtil.stateExcept_bind_ok h
      obtain ⟨c, s2, hc, hrest⟩ := ProofUtil.stateExcept_bind_ok hrest
      obtain ⟨_, s3, hob, hadd⟩ := ProofUtil.stateExcept_bind_ok hrest
      obtain ⟨hsh_eq, ho1⟩ := liftD_sm_ok hsh; obtain ⟨hc_eq, ho2⟩ := liftD_sm_ok hc
      obtain ⟨hd3, ho3, hhold⟩ := oblige_sm_ok hob; obtain ⟨hadd_eq, ho4⟩ := liftD_sm_ok hadd
      obtain ⟨s_sh, v_sh⟩ := bin_val (by decide) hsh_eq
      obtain ⟨s_cmp, v_cmp⟩ := cmp_val (by decide) hc_eq
      obtain ⟨s_add, v_add⟩ := bin_val (by decide) (hd3 ▸ hadd_eq)
      refine ⟨s_sh.trans (s_cmp.trans s_add),
        fun o ho => ho4 ▸ ho3 o (ho2 ▸ ho1 ▸ ho), fun V mf hV hobl => ?_⟩
      have hc2 := hV.mono s_add; have hvc1 : holds V c := hhold V (ho4 ▸ hobl)
      rw [holds, v_cmp V m0 mf hc2] at hvc1
      exact toAddr_nonzero al off sh a V (by simpa using hne0) (by simpa using hrange)
        (ult_of_holds (by omega) hvc1) (v_sh V m0 mf (hc2.mono s_cmp)) (v_add V m0 mf hV)
    · exact (ProofUtil.stateExcept_throw_ok h).elim

/-- `Int.icmp p 64 x x = Int.icmp p 64 0 0` for every predicate `p`. -/
theorem icmp_refl_eq_zero (p : ICmp) (x : UInt64) :
    Sem.Int.icmp p 64 x x = Sem.Int.icmp p 64 0 0 := by
  cases p <;> simp [Sem.Int.icmp, Sem.Int.slt]

/-- `Concrete.pcmp` agrees with `Int.icmp 64` on `Ptr.toAddr?` addresses unconditionally
(including when `a == b`). -/
theorem pcmp_of_toAddr {p : ICmp} {as1 as2 : Nat} {a b : Ptr} {u v : UInt64}
    (ha : a.toAddr? = some u) (hb : b.toAddr? = some v) :
    Concrete.pcmp p (.ptr as1 a) (.ptr as2 b) = .ok (Sem.Int.V.ofBool (Sem.Int.icmp p 64 u v)) := by
  unfold Concrete.pcmp
  by_cases hab : a = b
  · subst hab; rw [ha] at hb; cases hb
    have hbeq : (a == a) = true := by rcases a with ⟨al, o⟩; change (al == al && o == o) = true; simp
    simp [hbeq, icmp_refl_eq_zero, pure, Except.pure]
  · have hbeq : (a == b) = false := by
      rcases a with ⟨al1, o1⟩; rcases b with ⟨al2, o2⟩
      show (al1 == al2 && o1 == o2) = false
      by_cases h1 : al1 = al2 <;> simp_all
    have toAddr_lt : ∀ (q : Ptr) (w : UInt64), q.toAddr? = some w → q.alloc < Eval.unlinkedFnAlloc := by
      intro q w hq; unfold Ptr.toAddr? at hq
      split at hq
      · simp [Eval.unlinkedFnAlloc, Eval.fnPtrBase]; omega
      · split at hq
        · simp [Eval.unlinkedFnAlloc, Eval.fnPtrBase]; omega
        · cases hq
    have ha_lt := toAddr_lt a u ha; have hb_lt := toAddr_lt b v hb
    have hnf : (decide (Eval.unlinkedFnAlloc ≤ a.alloc) || decide (Eval.unlinkedFnAlloc ≤ b.alloc)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩
    simp [hbeq, hnf, Concrete.addrOf, ha, hb, bind, Except.bind, pure, Except.pure]

/-! ## Private `load`, `store`, `memset`, `memcpy`, and `bytesTy` helpers -/

/-- `putLE` at byte `j` inside `[o, o + n)`: byte value is `(x.toNat / 256 ^ (j - o)) % 256`. -/
theorem toNat_get!_putLE_in (d : ByteArray) (o : Nat) (x : UInt64) :
    ∀ n j, o ≤ j → j < o + n → j < d.size →
    ((putLE d o x n).get! j).toNat = (x.toNat / 256 ^ (j - o)) % 256
  | 0, _, _, h2, _ => by omega
  | n + 1, j, h1, h2, hsz => by
    simp only [putLE]
    by_cases he : j = o
    · subst he; rw [get!_putLE_out _ _ _ _ _ (.inl (by omega)), get!_set!]; simp [hsz, UInt64.toNat_toUInt8]
    · rw [toNat_get!_putLE_in (d.set! o x.toUInt8) (o + 1) (x / 256) n j (by omega) (by omega)
        (by rw [size_set!]; exact hsz), show (x / 256).toNat = x.toNat / 256 from UInt64.toNat_div ..,
        Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (j - (o + 1)).succ = j - o by omega]

/-- `Layout.readF` on a scalar leaf with no poison/undef states is `readLeaf`. -/
theorem decode_scalar_of_clean (L : Layout) (t : Ty) (d s : ByteArray) (o : Nat)
    (hr : L.resolve t = t) (hv : ∀ n e, t ≠ .vec n e) (ha : ∀ n e, t ≠ .arr n e)
    (hst : ∀ fs pk, t ≠ .struct fs pk) (hpt : ∀ pt sp, t ≠ .ptr pt sp)
    (hclean : ∀ j < leafSize t, s.get! (o + j) ≠ stPoison ∧ s.get! (o + j) ≠ stUndef) :
    L.decode t d s o = readLeaf t d o := by
  have hp := GroupLink.anyEq_false s stPoison o (leafSize t) fun j hj => (hclean j hj).1
  have hu := GroupLink.anyEq_false s stUndef o (leafSize t) fun j hj => (hclean j hj).2
  show L.readF (255 + 1) t d s o = _; rw [Layout.readF, hr]
  cases t with
  | vec n e => exact (hv n e rfl).elim
  | arr n e => exact (ha n e rfl).elim
  | struct fs pk => exact (hst fs pk rfl).elim
  | ptr pt sp => exact (hpt pt sp rfl).elim
  | _ => simp [hp, hu]

private theorem priv_load_scalar_core {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (ftz : Bool) (ty : Ty) {al o n : Nat} {info : Info}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    (hinit : ∀ i < n, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init)
    {bs : Array UInt8} (hbs_sz : bs.size = n) (hnb : n ≤ 8)
    (hbs : ∀ i < n, (bs[i]!).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat)
    (hinfo : L.info ty = .ok info) (hisz : info.size = n) (hleaf : leafSize ty = n)
    (hres : L.resolve ty = ty) (hv : ∀ m e, ty ≠ .vec m e) (ha_t : ∀ m e, ty ≠ .arr m e)
    (hst : ∀ fs pk, ty ≠ .struct fs pk) (hpt : ∀ pt s', ty ≠ .ptr pt s') :
    (∀ v, readLeaf ty pm.mem.allocs[al - sp.base]!.data o = .ok v →
      (Concrete.ops L ftz).load pm ty (.ptr 0 ⟨al, (o : Int)⟩) none = .ok v) ∧
    (getLE pm.mem.allocs[al - sp.base]!.data o n).toNat = GroupLink.leNat ⟨bs⟩ ∧
    GroupLink.leNat ⟨bs⟩ < 2 ^ 64 := by
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  have hdec : L.decode ty pm.mem.allocs[al - sp.base]!.data pm.mem.allocs[al - sp.base]!.state o =
      readLeaf ty pm.mem.allocs[al - sp.base]!.data o :=
    decode_scalar_of_clean L ty _ _ _ hres hv ha_t hst hpt fun j hj => by
      rw [hleaf] at hj; rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2,
        (ha.2.2.2.2 (o + j) (by omega) (hinit j hj)).2]; exact stInit_clean
  have hgle := getLE_congr pm.mem.allocs[al - sp.base]!.data ⟨bs⟩ o 0 n fun j hj => by
    rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2]; apply UInt8.toNat_inj.mp
    rw [(ha.2.2.2.2 (o + j) (by omega) (hinit j hj)).1, ← hbs j hj]; simp [ByteArray.get!, hj, hbs_sz]
  have hlt : GroupLink.leNat ⟨bs⟩ < 2 ^ 64 := by
    unfold GroupLink.leNat; rw [show (⟨bs⟩ : ByteArray).size = n from hbs_sz]
    exact Nat.lt_of_lt_of_le (GroupLink.leAt_lt ⟨bs⟩ 0 _)
      (by rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by omega) hnb)
  refine ⟨fun v hv => ?_, ?_, hlt⟩
  · simp only [Concrete.ops, priv_loc_ok hp hlo hhi, Mem.load, hinfo, hisz,
      mem_access_priv hp (n := n) (w := false) hlo hhi hlv hb, hdec, hv,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · rw [hgle, GroupLink.toNat_getLE ⟨bs⟩ 0 _ hnb]; unfold GroupLink.leNat; rw [show (⟨bs⟩ : ByteArray).size = n from hbs_sz]

/-- Private `Concrete.ops.load` of an integer scalar `i w` at offset `o`. -/
theorem priv_load_int {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (ftz : Bool) {al o w : Nat} (hw : w ≤ 64)
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + (w + 7) / 8 ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    (hinit : ∀ i < (w + 7) / 8, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init)
    {bs : Array UInt8} (hbs_sz : bs.size = (w + 7) / 8)
    (hbs : ∀ i < (w + 7) / 8, (bs[i]!).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat) :
    (Concrete.ops L ftz).load pm (.int w) (.ptr 0 ⟨al, (o : Int)⟩) none =
      .ok (.int w (UInt64.ofNat (GroupLink.leNat ⟨bs⟩ % 2 ^ w))) := by
  obtain ⟨hld, hgle, hlt⟩ := priv_load_scalar_core hp L ftz (.int w) hlo hhi hlv hb hinit hbs_sz (by omega) hbs
    (info := ⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩) rfl rfl rfl rfl
    (by nofun) (by nofun) (by nofun) (by nofun)
  apply hld; simp only [readLeaf, hw, ↓reduceIte, pure, Except.pure]; congr 2
  exact UInt64.toNat_inj.mp (by rw [toNat_and_mask _ _ hw, hgle, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt)])

/-- Private `Concrete.ops.load` of a float scalar `float k` at offset `o`. -/
theorem priv_load_flt {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (ftz : Bool) {al o : Nat} {k : FKind}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + k.bits / 8 ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    (hinit : ∀ i < k.bits / 8, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init)
    {bs : Array UInt8} (hbs_sz : bs.size = k.bits / 8)
    (hbs : ∀ i < k.bits / 8, (bs[i]!).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat) :
    (Concrete.ops L ftz).load pm (.float k) (.ptr 0 ⟨al, (o : Int)⟩) none =
      .ok (.flt k (UInt64.ofNat (GroupLink.leNat ⟨bs⟩))) := by
  obtain ⟨hld, hgle, hlt⟩ := priv_load_scalar_core hp L ftz (.float k) hlo hhi hlv hb hinit hbs_sz
    (by cases k <;> decide) hbs (info := ⟨k.bits / 8, k.bits / 8, k.bits / 8⟩) (by cases k <;> rfl) rfl rfl rfl
    (by nofun) (by nofun) (by nofun) (by nofun)
  apply hld; simp only [readLeaf, pure, Except.pure]; congr 2
  exact UInt64.toNat_inj.mp (by rw [hgle, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt])

/-- Updating bytes `[o, o + n)` of private allocation `al` in `pm.mem` with `d'` / `s'`. -/
theorem priv_update_alloc_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al : Nat} (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat} {d' s' : ByteArray}
    (hdsz : d'.size = (sp.allocs[al - sp.base]'(by omega)).size)
    (hssz : s'.size = d'.size)
    (hvals : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, j ∈ init' →
      (d'.get! j).toNat = ((bytes'.getD j (.imm 0)).val V 8).toNat ∧
      s'.get! j = stInit) :
    let idx := al - sp.base
    let a0 := pm.mem.allocs[idx]!
    let a' : Sem.Alloc := ⟨a0.kind, a0.as, d', s', a0.live, a0.name, hssz⟩
    PrivOK V (sp.setBytes al bytes' init')
      { pm with mem := { allocs := pm.mem.allocs.set! idx a' } } := by
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  refine privOK_update_slot hp (al - sp.base) rfl rfl (by simp [SPriv.setBytes]) (by simp) (fun h1 h2 => ?_) (fun i h1 h2 hne => ?_)
  · simp only [SPriv.setBytes, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self,
      getElem!_pos sp.allocs (al - sp.base) hk1, getElem!_pos pm.mem.allocs (al - sp.base) hk2]
    exact ⟨ha.1, ha.2.1, hdsz, ha.2.2.2.1, hvals⟩
  · simp [SPriv.setBytes, Array.set!_eq_setIfInBounds,
      Array.getElem_setIfInBounds_ne (by simpa [SPriv.setBytes] using h1) (Ne.symm hne),
      Array.getElem_setIfInBounds_ne (by simpa using h2) (Ne.symm hne)]

/-- Unified byte-span update lemma for `copyIn` (`store`, `memcpy`) and `fill` (`memset`). -/
private theorem priv_span_update_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al o n : Nat} (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    {d' s' : ByteArray} {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hdsz : d'.size = pm.mem.allocs[al - sp.base]!.data.size)
    (hssz : s'.size = d'.size)
    (hin : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, o ≤ j → j < o + n →
      (d'.get! j).toNat = ((bytes'.getD j (.imm 0)).val V 8).toNat ∧ s'.get! j = stInit)
    (hout_d : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      d'.get! j = pm.mem.allocs[al - sp.base]!.data.get! j ∧
      s'.get! j = pm.mem.allocs[al - sp.base]!.state.get! j)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    let idx := al - sp.base
    let a0 := pm.mem.allocs[idx]!
    PrivOK V (sp.setBytes al bytes' init')
      { pm with mem := { allocs := pm.mem.allocs.set! idx ⟨a0.kind, a0.as, d', s', a0.live, a0.name, hssz⟩ } } := by
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  refine priv_update_alloc_ok hp hlo hhi
    (by rw [hdsz, getElem!_pos pm.mem.allocs (al - sp.base) hk2]; exact ha.2.2.1) hssz fun j hj hmem => ?_
  by_cases hc : o ≤ j ∧ j < o + n
  · exact hin j hj hc.1 hc.2
  · obtain ⟨hd, hs⟩ := hout_d j hj (by omega)
    have hmem0 := hinit_out j hj (by omega) hmem
    rw [hd, hs, getElem!_pos pm.mem.allocs (al - sp.base) hk2]
    exact ⟨by rw [(ha.2.2.2.2 j hj hmem0).1, ← hout j hj (by omega)], (ha.2.2.2.2 j hj hmem0).2⟩

private theorem priv_copyIn_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al o n : Nat} (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    {dc sc : ByteArray} {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin_d : ∀ i < n, (dc.get! i).toNat = ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat)
    (hin_s : ∀ i < n, sc.get! i = stInit)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    let idx := al - sp.base
    let a0 := pm.mem.allocs[idx]!
    let d' := copyIn a0.data o dc 0 n
    let s' := copyIn a0.state o sc 0 n
    let hwf : s'.size = d'.size := by rw [size_copyIn, size_copyIn]; exact a0.wf
    PrivOK V (sp.setBytes al bytes' init')
      { pm with mem := { allocs := pm.mem.allocs.set! idx ⟨a0.kind, a0.as, d', s', a0.live, a0.name, hwf⟩ } } := by
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; omega
  have ha := hp.2.2.2 (al - sp.base) (by omega) hk2
  have hj_ds : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size,
      j < pm.mem.allocs[al - sp.base]!.data.size ∧ j < pm.mem.allocs[al - sp.base]!.state.size := fun j hj => by
    have hd : j < pm.mem.allocs[al - sp.base]!.data.size := by
      rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, ha.2.2.1]; exact hj
    exact ⟨hd, pm.mem.allocs[al - sp.base]!.wf ▸ hd⟩
  refine priv_span_update_ok hp hlo hhi (size_copyIn ..)
    (by rw [size_copyIn, size_copyIn]; exact pm.mem.allocs[al - sp.base]!.wf)
    (fun j hj h1 h2 => by
      obtain ⟨hjd, hjs⟩ := hj_ds j hj
      rw [get!_copyIn, get!_copyIn, ite_eq_left (by omega), ite_eq_left (by omega)]
      have h' := hin_d (j - o) (by omega); rw [show o + (j - o) = j by omega] at h'
      exact ⟨by simpa using h', by simpa using hin_s (j - o) (by omega)⟩)
    (fun j _ hord => by rw [get!_copyIn, get!_copyIn, ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩)
    hout hinit_out

private theorem priv_mem_store_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (ftz : Bool) {ty : Ty} {v : Val} {al o n : Nat} {info : Info} {dc sc : ByteArray}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    (hinfo : L.info ty = .ok info) (hisz : info.size = n) (henc : L.encode ty v n = .ok (dc, sc))
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin_d : ∀ i < n, (dc.get! i).toNat = ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat)
    (hin_s : ∀ i < n, sc.get! i = stInit)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ pm', (Concrete.ops L ftz).store pm ty v (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes' init') pm' := by
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; omega
  refine ⟨_, ?_, priv_copyIn_ok hp hlo hhi hin_d hin_s hout hinit_out⟩
  simp only [Concrete.ops, priv_loc_ok hp hlo hhi, Mem.store, hinfo, hisz,
    mem_access_priv hp (n := n) (w := true) hlo hhi hlv hb, henc,
    bind, Except.bind, pure, Except.pure, Except.mapError]
  congr 3; exact array_set!_double pm.mem.allocs (al - sp.base) _ hk2

private theorem priv_store_scalar_aux {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (ftz : Bool) {ty : Ty} {v : Val} {al o n : Nat} {x : UInt64} {info : Info}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    (hinfo : L.info ty = .ok info) (hisz : info.size = n)
    (henc : L.encode ty v n = .ok (putLE (zeros n) 0 x n, fill ⟨Array.replicate n stUndef⟩ 0 stInit n))
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin : ∀ i < n, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (x.toNat / 256 ^ i) % 256)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ pm', (Concrete.ops L ftz).store pm ty v (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes' init') pm' :=
  priv_mem_store_ok hp L ftz hlo hhi hlv hb hinfo hisz henc
    (fun i hi => by
      simpa [hin i hi] using toNat_get!_putLE_in (zeros n) 0 x n i (Nat.zero_le _) (by omega)
        (by simp [zeros, ByteArray.size]; omega))
    (fun i hi => by simp only [get!_fill, ByteArray.size, Array.size_replicate]; rw [ite_eq_left (by omega)])
    hout hinit_out

/-- Private `Concrete.ops.store` of an integer scalar `i w` at offset `o`. -/
theorem priv_store_int {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (ftz : Bool) {al o w : Nat} (hw : w ≤ 64) {x : UInt64} (hx : x.toNat < 2 ^ w)
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + (w + 7) / 8 ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin : ∀ i < (w + 7) / 8, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (x.toNat / 256 ^ i) % 256)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + (w + 7) / 8 ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + (w + 7) / 8 ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ pm', (Concrete.ops L ftz).store pm (.int w) (.int w x) (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes' init') pm' := by
  have hm : x &&& mask w = x := UInt64.toNat_inj.mp (by rw [toNat_and_mask _ _ hw, Nat.mod_eq_of_lt hx])
  exact priv_store_scalar_aux hp L ftz hlo hhi hlv hb
    (info := ⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩) rfl rfl
    (by unfold Layout.encode; show L.writeF (255 + 1) _ _ _ _ 0 = _
        simp [Layout.writeF, Layout.resolve, leafBits, hw, hm, bind, Except.bind, pure, Except.pure])
    hin hout hinit_out

/-- Private `Concrete.ops.store` of a float scalar `float k` at offset `o`. -/
theorem priv_store_flt {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (ftz : Bool) {al o : Nat} {k : FKind} {x : UInt64}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + k.bits / 8 ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin : ∀ i < k.bits / 8, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (x.toNat / 256 ^ i) % 256)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + k.bits / 8 ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + k.bits / 8 ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ pm', (Concrete.ops L ftz).store pm (.float k) (.flt k x) (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes' init') pm' :=
  priv_store_scalar_aux hp L ftz hlo hhi hlv hb
    (info := ⟨k.bits / 8, k.bits / 8, k.bits / 8⟩) (by cases k <;> rfl) rfl
    (by unfold Layout.encode; show L.writeF (255 + 1) _ _ _ _ 0 = _
        simp [Layout.writeF, Layout.resolve, leafBits, bind, Except.bind, pure, Except.pure])
    hin hout hinit_out

private theorem priv_setBytes_noop_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al : Nat} (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size,
      ((bytes'.getD j (.imm 0)).val V 8).toNat =
      (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size,
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    PrivOK V (sp.setBytes al bytes' init') pm := by
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have ha := hp.2.2.2 (al - sp.base) hk1 (by rw [hp.2.2.1]; exact hk1)
  refine privOK_update_slot hp (al - sp.base) rfl rfl (by simp [SPriv.setBytes]) rfl (fun h1 h2 => ?_) (fun i h1 _ hne => ?_)
  · simp only [SPriv.setBytes, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self,
      getElem!_pos sp.allocs (al - sp.base) hk1]
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, fun j hj hmem =>
      let h0 := hinit_out j hj hmem
      ⟨by rw [(ha.2.2.2.2 j hj h0).1, ← hout j hj], (ha.2.2.2.2 j hj h0).2⟩⟩
  · simp [SPriv.setBytes, Array.set!_eq_setIfInBounds,
      Array.getElem_setIfInBounds_ne (by simpa [SPriv.setBytes] using h1) (Ne.symm hne)]

/-- Private `Concrete.memset` matches updating `bytes[o ..< o + n]` to `v`. -/
theorem priv_memset_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {al o n : Nat} {v : Arg} {c : UInt8} (hc : c.toNat = (v.val V 8).toNat)
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin : ∀ i < n, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (v.val V 8).toNat)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ m', Concrete.memset pm.mem ⟨al - sp.base + firstId, (o : Int)⟩ c n = .ok m' ∧
      PrivOK V (sp.setBytes al bytes' init') { pm with mem := m' } := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨pm.mem, by simp [Concrete.memset, pure, Except.pure],
      priv_setBytes_noop_ok hp hlo hhi (fun j hj => hout j hj (by omega)) (fun j hj => hinit_out j hj (by omega))⟩
  · have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; omega
    have ha := hp.2.2.2 (al - sp.base) (by omega) hk2
    have hwf : (fill pm.mem.allocs[al - sp.base]!.state o stInit n).size =
        (fill pm.mem.allocs[al - sp.base]!.data o c n).size := by
      rw [size_fill, size_fill]; exact pm.mem.allocs[al - sp.base]!.wf
    refine ⟨_, ?_, priv_span_update_ok hp hlo hhi (size_fill ..) hwf (fun j hj h1 h2 => ?_)
      (fun j _ hord => by rw [get!_fill, get!_fill, ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩)
      hout hinit_out⟩
    · unfold Concrete.memset Concrete.setBytes
      simp only [hn0, ↓reduceIte, mem_access_priv hp (n := n) (w := true) hlo hhi hlv hb,
        bind, Except.bind, Option.getD_none, hwf, ↓reduceDIte, pure, Except.pure]
      rw [array_set!_double _ _ _ hk2]
    · have hjd : j < pm.mem.allocs[al - sp.base]!.data.size := by
        rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, ha.2.2.1]; exact hj
      have hjs : j < pm.mem.allocs[al - sp.base]!.state.size := pm.mem.allocs[al - sp.base]!.wf ▸ hjd
      rw [get!_fill, get!_fill, ite_eq_left (by omega), ite_eq_left (by omega)]
      have hi := hin (j - o) (by omega); rw [show o + (j - o) = j by omega] at hi
      exact ⟨hc.trans hi.symm, rfl⟩

/-- Private-to-private `Concrete.memcpy` preserves `PrivOK`. -/
theorem priv_memcpy_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    {alD oD alS oS n : Nat}
    (hloD : sp.base ≤ alD) (hhiD : alD < sp.base + sp.allocs.size)
    (hlvD : (sp.allocs[alD - sp.base]'(by omega)).live = true)
    (hbD : oD + n ≤ (sp.allocs[alD - sp.base]'(by omega)).size)
    (hloS : sp.base ≤ alS) (hhiS : alS < sp.base + sp.allocs.size)
    (hlvS : (sp.allocs[alS - sp.base]'(by omega)).live = true)
    (hbS : oS + n ≤ (sp.allocs[alS - sp.base]'(by omega)).size)
    (hinitS : ∀ i < n, oS + i ∈ (sp.allocs[alS - sp.base]'(by omega)).init)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin : ∀ i < n, ((bytes'.getD (oD + i) (.imm 0)).val V 8).toNat =
      (((sp.allocs[alS - sp.base]'(by omega)).bytes.getD (oS + i) (.imm 0)).val V 8).toNat)
    (hout : ∀ j < (sp.allocs[alD - sp.base]'(by omega)).size, (j < oD ∨ oD + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat =
      (((sp.allocs[alD - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[alD - sp.base]'(by omega)).size, (j < oD ∨ oD + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[alD - sp.base]'(by omega)).init) :
    ∃ m', Concrete.memcpy pm.mem ⟨alD - sp.base + firstId, (oD : Int)⟩
        ⟨alS - sp.base + firstId, (oS : Int)⟩ n = .ok m' ∧
      PrivOK V (sp.setBytes alD bytes' init') { pm with mem := m' } := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨pm.mem, by simp [Concrete.memcpy, pure, Except.pure],
      priv_setBytes_noop_ok hp hloD hhiD (fun j hj => hout j hj (by omega)) (fun j hj => hinit_out j hj (by omega))⟩
  · have hkD2 : alD - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; omega
    have hkS2 : alS - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; omega
    have haS := hp.2.2.2 (alS - sp.base) (by omega) hkS2
    have hex_get : ∀ (b : ByteArray) (a e k : Nat), e ≤ b.size → a + k < e →
        (b.extract a e).get! k = b.get! (a + k) := fun b a e k he hk => by
      have hlt : k < (b.extract a e).size := by rw [ByteArray.size_extract]; omega
      show (b.extract a e).data[k]! = b.data[a + k]!
      rw [getElem!_pos _ k hlt, getElem!_pos b.data (a + k) (by show a + k < b.size; omega)]
      exact ByteArray.getElem_extract hlt
    have hsd : oS + n ≤ pm.mem.allocs[alS - sp.base]!.data.size := by
      rw [getElem!_pos pm.mem.allocs (alS - sp.base) hkS2, haS.2.2.1]; exact hbS
    have hss : oS + n ≤ pm.mem.allocs[alS - sp.base]!.state.size := pm.mem.allocs[alS - sp.base]!.wf ▸ hsd
    have hwf : (copyIn pm.mem.allocs[alD - sp.base]!.state oD (pm.mem.allocs[alS - sp.base]!.state.extract oS (oS + n)) 0 n).size =
        (copyIn pm.mem.allocs[alD - sp.base]!.data oD (pm.mem.allocs[alS - sp.base]!.data.extract oS (oS + n)) 0 n).size := by
      rw [size_copyIn, size_copyIn]; exact pm.mem.allocs[alD - sp.base]!.wf
    refine ⟨_, ?_, priv_copyIn_ok hp hloD hhiD
      (dc := pm.mem.allocs[alS - sp.base]!.data.extract oS (oS + n))
      (sc := pm.mem.allocs[alS - sp.base]!.state.extract oS (oS + n)) ?_ ?_ hout hinit_out⟩
    · unfold Concrete.memcpy Concrete.setBytes
      simp only [hn0, ↓reduceIte, mem_access_priv hp (n := n) (w := false) hloS hhiS hlvS hbS,
        mem_access_priv hp (n := n) (w := true) hloD hhiD hlvD hbD,
        bind, Except.bind, Option.getD_none, hwf, ↓reduceDIte, pure, Except.pure]
      rw [array_set!_double _ _ _ hkD2]
    · intro i hi
      rw [hex_get _ oS (oS + n) i hsd (by omega), getElem!_pos pm.mem.allocs (alS - sp.base) hkS2,
        (haS.2.2.2.2 (oS + i) (by omega) (hinitS i hi)).1, hin i hi]
    · intro i hi
      rw [hex_get _ oS (oS + n) i hss (by omega), getElem!_pos pm.mem.allocs (alS - sp.base) hkS2]
      exact (haS.2.2.2.2 (oS + i) (by omega) (hinitS i hi)).2

/-- When `i8` has alloc size 1, `L.info (bytesTy n)` has size `n` and alloc size `n`. -/
theorem info_bytesTy (L : Layout) (hi8 : (L.info (.int 8)).toOption.map (·.alloc) = some 1) (n : Nat) :
    ∃ al, L.info (GroupEval.bytesTy n) = .ok ⟨n, al, n⟩ ∧ L.info (.int 8) = .ok ⟨1, al, 1⟩ := by
  have h8 : L.info (.int 8) = .ok ⟨1, alignFor L.intAlign 8, roundUp 1 (alignFor L.intAlign 8)⟩ := rfl
  rw [h8] at hi8; simp only [Except.toOption, Option.map_some, Option.some.injEq] at hi8
  refine ⟨alignFor L.intAlign 8, ?_, by rw [h8, hi8]⟩
  show L.infoF (255 + 1) (.arr n (.int 8)) = _
  simp only [Layout.infoF, bind, Except.bind, pure, Except.pure]
  rw [show (8 + 7) / 8 = 1 from rfl, hi8, Nat.one_mul]

/-- Decoding `bytesTy n` (`[n x i8]`) from clean bytes `d` produces `.agg` of the `n` byte `.int 8` values. -/
theorem decode_bytesTy (L : Layout) (hi8 : (L.info (.int 8)).toOption.map (·.alloc) = some 1)
    (n : Nat) (d s : ByteArray) (o : Nat)
    (hclean : ∀ j < n, s.get! (o + j) ≠ stPoison ∧ s.get! (o + j) ≠ stUndef) :
    L.decode (GroupEval.bytesTy n) d s o =
      .ok (.agg ((Array.range n).map fun i => .int 8 (d.get! (o + i)).toUInt64)) := by
  obtain ⟨_, _, h8⟩ := info_bytesTy L hi8 n
  show L.readF (255 + 1) (.arr n (.int 8)) d s o = _
  simp only [Layout.readF, Layout.resolve, h8, bind, Except.bind]
  have hstep : ∀ i < n, L.readF 255 (.int 8) d s (o + i * 1) = .ok (.int 8 (d.get! (o + i)).toUInt64) := by
    intro i hi; rw [Nat.mul_one]
    have h1 := decode_scalar_of_clean L (.int 8) d s (o + i) rfl (by nofun) (by nofun) (by nofun) (by nofun)
      (fun j hj => by simp [leafSize] at hj; subst hj; simpa using hclean i hi)
    have h2 : L.readF 255 (.int 8) d s (o + i) = L.decode (.int 8) d s (o + i) := by
      show L.readF (254 + 1) (.int 8) d s (o + i) = L.readF (255 + 1) (.int 8) d s (o + i)
      simp only [Layout.readF, Layout.resolve]
    rw [h2, h1]
    simp only [readLeaf, show (8 : Nat) ≤ 64 by decide, ↓reduceIte,
      show (8 + 7) / 8 = 1 by decide, getLE, UInt64.zero_mul, UInt64.add_zero]
    congr 2; apply UInt64.toNat_inj.mp
    rw [toNat_and_mask _ _ (by decide), UInt8.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (d.get! (o + i)).toNat_lt
  have hmap : (Array.range n).mapM (fun i => L.readF 255 (.int 8) d s (o + i * 1)) =
      .ok ((Array.range n).map fun i => .int 8 (d.get! (o + i)).toUInt64) := by
    obtain ⟨rs, hrs, hlen, hp⟩ := ProofUtil.list_mapM_range_except_ok (n := n)
      (P := fun i v => v = .int 8 (d.get! (o + i)).toUInt64) (fun i hi => ⟨_, hstep i hi, rfl⟩)
    rw [Array.mapM_eq_mapM_toList, Array.toList_range, hrs]
    simp only [Functor.map, Except.map, Except.ok.injEq]
    exact Array.ext (by simp [hlen]) fun i h1 h2 => by
      simp only [List.getElem_toArray, Array.getElem_map, Array.getElem_range]
      exact hp i (by simpa using h1)
  change (do let es ← (Array.range n).mapM (fun i => L.readF 255 (.int 8) d s (o + i * 1)); pure (Val.agg es)) = _
  rw [hmap]; rfl

/-- Writing `.agg` of `n` byte `.int 8` values at offset `o` updates `d` and `s` byte-by-byte. -/
theorem writeF_bytesTy (L : Layout) (hi8 : (L.info (.int 8)).toOption.map (·.alloc) = some 1)
    (n : Nat) (es : Array Val) (bs : Array UInt8)
    (hes : es.size = n) (hbs : bs.size = n)
    (hval : ∀ i (hi : i < n), (es[i]'(hes ▸ hi)) = .int 8 ((bs[i]'(hbs ▸ hi)).toUInt64))
    (d s : ByteArray) (o : Nat) (_ho : o + n ≤ d.size) (_hwf : s.size = d.size) :
    ∃ d' s', L.writeF layoutFuel (GroupEval.bytesTy n) (.agg es) d s o = .ok (d', s') ∧
      d'.size = d.size ∧ s'.size = s.size ∧
      (∀ j < d.size, d'.get! j = if o ≤ j ∧ j < o + n then bs[j - o]! else d.get! j) ∧
      (∀ j < s.size, s'.get! j = if o ≤ j ∧ j < o + n then stInit else s.get! j) := by
  obtain ⟨_, _, h8⟩ := info_bytesTy L hi8 n
  obtain ⟨⟨d', s'⟩, hf, hds, hss, hdv, hsv⟩ := nat_foldM_ok es.size
    (fun i _ ds => L.writeF 255 (.int 8) es[i] ds.1 ds.2 (o + i * 1))
    (fun k ds => ds.1.size = d.size ∧ ds.2.size = s.size ∧
      (∀ j < d.size, ds.1.get! j = if o ≤ j ∧ j < o + k then bs[j - o]! else d.get! j) ∧
      (∀ j < s.size, ds.2.get! j = if o ≤ j ∧ j < o + k then stInit else s.get! j))
    (fun i hi ds ⟨hds1, hss1, hdv1, hsv1⟩ => by
      have hi' : i < n := hes ▸ hi
      have hmi : (bs[i]'(hbs ▸ hi')).toUInt64 &&& mask 8 = (bs[i]'(hbs ▸ hi')).toUInt64 :=
        UInt64.toNat_inj.mp (by rw [toNat_and_mask _ _ (by decide), UInt8.toNat_toUInt64,
          Nat.mod_eq_of_lt (bs[i]'(hbs ▸ hi')).toNat_lt])
      have hto8 : (bs[i]'(hbs ▸ hi')).toUInt64.toUInt8 = bs[i]'(hbs ▸ hi') :=
        UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64,
          Nat.mod_eq_of_lt (bs[i]'(hbs ▸ hi')).toNat_lt])
      have hw1 : L.writeF 255 (.int 8) es[i] ds.1 ds.2 (o + i * 1) =
          .ok (ds.1.set! (o + i) (bs[i]'(hbs ▸ hi')), ds.2.set! (o + i) stInit) := by
        rw [hval i hi', Nat.mul_one]; show L.writeF (254 + 1) _ _ _ _ (o + i) = _
        simp [Layout.writeF, Layout.resolve, leafBits, hmi, putLE, fill, bind, Except.bind,
          pure, Except.pure, hto8]
      refine ⟨_, hw1, by rw [size_set!, hds1], by rw [size_set!, hss1], fun j hj => ?_, fun j hj => ?_⟩
      · rw [get!_set!, hds1]; by_cases he : o + i = j
        · subst he; simp [show o + i < d.size by omega, show o ≤ o + i by omega, getElem!_pos bs i (hbs ▸ hi')]
        · simp only [he, false_and, ↓reduceIte, hdv1 j hj]; grind
      · rw [get!_set!, hss1]; by_cases he : o + i = j
        · subst he; simp [show o + i < s.size by omega, show o ≤ o + i by omega]
        · simp only [he, false_and, ↓reduceIte, hsv1 j hj]; grind)
    (d, s) ⟨rfl, rfl, fun _ _ => by simp; omega, fun _ _ => by simp; omega⟩
  rw [hes] at hdv hsv
  refine ⟨d', s', ?_, hds, hss, hdv, hsv⟩
  show L.writeF (255 + 1) (.arr n (.int 8)) (.agg es) d s o = _
  simp only [Layout.writeF, Layout.resolve, hes, ne_eq, not_true_eq_false, ↓reduceIte, h8, bind, Except.bind]
  exact hf

/-- Loading `bytesTy n` from private allocation `al` and encoding via `Concrete.codec` returns
exact `n` bytes matching `sp.allocs[al - sp.base]`. -/
theorem priv_loadBytes_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (hi8 : (L.info (.int 8)).toOption.map (·.alloc) = some 1)
    (ftz : Bool) {al o n : Nat}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    (hinit : ∀ i < n, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ v bs, (Concrete.ops L ftz).load pm (GroupEval.bytesTy n) (.ptr 0 ⟨al, (o : Int)⟩) none = .ok v ∧
      (Concrete.codec L ftz).enc (GroupEval.bytesTy n) v = .ok bs ∧
      bs.size = n ∧
      ∀ i < n, (bs.data[i]!).toNat =
        (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat := by
  obtain ⟨_, hbt, _⟩ := info_bytesTy L hi8 n
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; omega
  have ha := hp.2.2.2 (al - sp.base) (by omega) hk2
  have hdec := decode_bytesTy L hi8 n pm.mem.allocs[al - sp.base]!.data pm.mem.allocs[al - sp.base]!.state o
    fun j hj => by rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, (ha.2.2.2.2 (o + j) (by omega) (hinit j hj)).2]; exact stInit_clean
  let bArr : Array UInt8 := (Array.range n).map fun i => pm.mem.allocs[al - sp.base]!.data.get! (o + i)
  let es : Array Val := (Array.range n).map fun i => .int 8 (pm.mem.allocs[al - sp.base]!.data.get! (o + i)).toUInt64
  obtain ⟨d', s', hwf, hds, hss, hdv, hsv⟩ := writeF_bytesTy L hi8 n es bArr
    (by simp [es]) (by simp [bArr]) (fun _ _ => by simp [es, bArr])
    (zeros n) ⟨Array.replicate n stUndef⟩ 0 (by simp [zeros, ByteArray.size]) (by simp [zeros, ByteArray.size])
  have hno_p : anyEq s' 0 stPoison n = false :=
    GroupLink.anyEq_false s' stPoison 0 n fun j hj => by
      rw [Nat.zero_add, hsv j (by simp [ByteArray.size]; exact hj), ite_eq_left (by omega)]; decide
  refine ⟨.agg es, d', ?_, ?_, by rw [hds]; simp [zeros, ByteArray.size], fun i hi => ?_⟩
  · simp only [Concrete.ops, priv_loc_ok hp hlo hhi, Mem.load, hbt,
      mem_access_priv hp (n := n) (w := false) hlo hhi hlv hb, hdec,
      bind, Except.bind, pure, Except.pure, Except.mapError, es]
  · show (do let (d, s) ← L.encode (GroupEval.bytesTy n) (.agg es) (Concrete.size L (GroupEval.bytesTy n))
             if anyEq s 0 stPoison (Concrete.size L (GroupEval.bytesTy n)) then _ else pure d : R ByteArray) = _
    rw [show Concrete.size L (GroupEval.bytesTy n) = n by simp [Concrete.size, hbt, Except.toOption]]
    simp only [Layout.encode, hwf, hno_p, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  · have hget := hdv i (by simp [zeros, ByteArray.size]; exact hi)
    simp only [show 0 ≤ i ∧ i < 0 + n by omega, and_self, ↓reduceIte, Nat.sub_zero] at hget
    show (d'.get! i).toNat = _
    rw [hget, getElem!_pos bArr i (by simp [bArr, hi])]; simp only [bArr, Array.getElem_map, Array.getElem_range]
    rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2]; exact (ha.2.2.2.2 (o + i) (by omega) (hinit i hi)).1

/-- Decoding `bs` (`bs.size = n`) via `Concrete.codec.dec (bytesTy n)` and storing into private
allocation `al` at offset `o` updates `pm` cleanly and preserves `PrivOK`. -/
theorem priv_storeBytes_ok {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm)
    (L : Layout) (hi8 : (L.info (.int 8)).toOption.map (·.alloc) = some 1)
    (ftz : Bool) {al o n : Nat} {bs : ByteArray} (hbs : bs.size = n)
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin : ∀ i < n, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (bs.data[i]!).toNat)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat =
      (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ v pm', (Concrete.codec L ftz).dec (GroupEval.bytesTy n) bs = .ok v ∧
      (Concrete.ops L ftz).store pm (GroupEval.bytesTy n) v (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes' init') pm' := by
  obtain ⟨_, hbt, _⟩ := info_bytesTy L hi8 n
  let es : Array Val := (Array.range n).map fun i => .int 8 (bs.get! (0 + i)).toUInt64
  have hdec : (Concrete.codec L ftz).dec (GroupEval.bytesTy n) bs = .ok (.agg es) := by
    show (if Concrete.size L (GroupEval.bytesTy n) < bs.size then _ else _) = _
    rw [show Concrete.size L (GroupEval.bytesTy n) = n by simp [Concrete.size, hbt, Except.toOption],
      hbs, ite_eq_right (by omega)]
    exact decode_bytesTy L hi8 n bs ⟨Array.replicate n stInit⟩ 0 fun j hj => by
      rw [GroupLink.get!_replicate n (0 + j) stInit (by omega)]; exact stInit_clean
  obtain ⟨dc, sc, hwf, _, _, hdv, hsv⟩ := writeF_bytesTy L hi8 n es bs.data (by simp [es]) hbs
    (fun i hi => by simp [es, ByteArray.get!, getElem!_pos bs.data i (by show i < bs.size; omega)])
    (zeros n) ⟨Array.replicate n stUndef⟩ 0 (by simp [zeros, ByteArray.size]) (by simp [zeros, ByteArray.size])
  obtain ⟨pm', hst', hpr'⟩ := priv_mem_store_ok hp L ftz hlo hhi hlv hb hbt rfl hwf
    (fun i hi => by
      have hdc := hdv i (by simp [zeros, ByteArray.size]; exact hi)
      simp only [show 0 ≤ i ∧ i < 0 + n by omega, and_self, ↓reduceIte, Nat.sub_zero] at hdc
      rw [hdc, hin i hi])
    (fun i hi => by
      have hsc := hsv i (by simp [ByteArray.size]; exact hi)
      simpa only [show 0 ≤ i ∧ i < 0 + n by omega, and_self, ↓reduceIte] using hsc)
    hout hinit_out
  exact ⟨.agg es, pm', hdec, hst', hpr'⟩

end AIRLean.Prove
