import AIRLean.Prove.Equiv
import AIRLean.Prove.RelSim
import AIRLean.Prove.Sound
import AIRLean.Prove.SoundExtra

/-!
# Soundness of bit-exact kernel equivalence checking (`proveEquiv`, V40b / Wave 2D / Wave 3A)

* `proveEquiv_sound`: if `proveEquivOKSym s proof = true` (monolithic LRAT certificate), then for
  every pair of initial memories `m0_1` (for `c1`) and `m0_2` (for `c2`) satisfying each launch's
  fixed bytes (`c1.Fixed m0_1`, `c2.Fixed m0_2`), agreeing on all spec buffers
  (`EquivBufAgree c1 c2 m0_1 m0_2`), and satisfying the spec's `require`s (`EquivRequires c1 s m0_1`),
  every complete execution of `c1` and every complete execution of `c2` terminate cleanly with all
  accesses in bounds, and produce **bit-for-bit identical** final bytes across every compared spec
  buffer (`EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size)`).
  Threadgroup allocations (`tgAllocs`), module globals, total allocation counts, and buffer
  allocation IDs may differ arbitrarily between `c1` and `c2` (e.g., naive vs threadgroup-tiled
  kernels), and scratch buffers listed in `uncompared` are excluded from final-memory comparison.
* `proveEquiv_sound_sliced`: the same guarantee for parallel per-goal sliced LRAT certificates
  (`proveEquivOKSliced s proofs = true`).
* `proveEquiv_sound_terminates`, `proveEquiv_sound_sliced_terminates`: unconditional total
  soundness discharging the `hrun1`/`hrun2` halting existence hypotheses via
  `run_terminates_all` (every threadgroup terminates cleanly and every schedule of any
  non-empty threadgroup is step-bounded and deadlock-free).
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases AIRLean.Epoch
open AIRLean.Sem.Group (Loc MTh kstep kernel)

/-- Two initial memories `m0_1` (for `c1`) and `m0_2` (for `c2`) agree on every spec buffer:
for each spec buffer `(b1, as1, al1)` in `c1` and matching `(b2, as2, al2)` in `c2`
(`b1.name = b2.name`), every byte offset has the same initial value. -/
def EquivBufAgree (c1 c2 : Ctx) (m0_1 m0_2 : Loc → UInt8) : Prop :=
  ∀ b1 as1 al1 b2 as2 al2,
    findBufByName c1 b1.name = some (b1, as1, al1) →
    findBufByName c2 b1.name = some (b2, as2, al2) →
    ∀ sp off, m0_1 { space := sp, alloc := al1, off } = m0_2 { space := sp, alloc := al2, off }

/-- Extend memory `m0` by mapping canonical buffer input locations (`alloc = base + idx`) to
the corresponding spec-buffer bytes of `m0_1`, leaving all real allocations (`alloc < base`)
unchanged as `m0`. -/
def equivExtMem (c1 : Ctx) (base : Nat) (m0_1 m0 : Loc → UInt8) (l : Loc) : UInt8 :=
  if base ≤ l.alloc then
    match c1.setup.bufAt[l.alloc - base]? with
    | some (_, _, al1) => m0_1 { l with alloc := al1 }
    | none => 0
  else m0 l

/-- The spec's `require`s hold on `c1`'s initial memory `m0_1`. -/
def EquivRequires (c1 : Ctx) (s : EquivSym) (m0_1 : Loc → UInt8) : Prop :=
  ∀ a ∈ s.reqs, holds (s.specDag.evalV (equivExtMem c1 s.canonBase m0_1 m0_1) (fun _ => 0)) a

/-- Final memories `mf1` (of `c1`) and `mf2` (of `c2`) agree bit-for-bit on every compared spec
buffer (every spec buffer whose name is not in `uncompared`). -/
def EquivComparedEq (c1 c2 : Ctx) (uncompared : List String) (mf1 mf2 : Loc → UInt8) : Prop :=
  ∀ b1 as1 al1 b2 as2 al2,
    findBufByName c1 b1.name = some (b1, as1, al1) →
    findBufByName c2 b1.name = some (b2, as2, al2) →
    comparedBuf uncompared b1 = true →
    ∀ off, mf1 { space := as1, alloc := al1, off } = mf2 { space := as2, alloc := al2, off }

/-! ## Layout and buffer lookup lemmas -/

private theorem distinctBy_eq {α β : Type} [Inhabited α] [BEq β] [LawfulBEq β]
    {xs : Array α} {f : α → β} (hd : distinctBy xs f = true)
    {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) (heq : f xs[i] = f xs[j]) : i = j := by
  unfold distinctBy at hd
  rw [List.all_eq_true] at hd
  have hi' := hd i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hi'
  have hij := hi' j (List.mem_range.mpr hj)
  rw [getElem!_pos xs i hi, getElem!_pos xs j hj] at hij
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hij
  rcases hij with h | h
  · exact h
  · exact (h heq).elim

private theorem mem_get?_lt {m : Mem} {id : Nat} {a : Alloc} (h : m.get? id = some a) :
    id < firstId + m.allocs.size := by
  unfold Mem.get? at h
  split at h
  · cases h
  · rename_i hge
    by_cases hlt : id - firstId < m.allocs.size
    · omega
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; cases h

private theorem fixedByte_lt {c : Ctx} {l : Loc} {v : Nat} (h : c.fixedByte l = some v) :
    l.alloc < firstId + c.setup.mem.allocs.size := by
  unfold Ctx.fixedByte at h
  dsimp only [bind, Option.bind] at h
  split at h
  · cases h
  · cases hm : c.setup.mem.get? l.alloc with
    | none => rw [hm] at h; cases h
    | some a => exact mem_get?_lt hm

private theorem findBufByName_mem {c : Ctx} {name : String} {e : Buf × Nat × Nat}
    (h : findBufByName c name = some e) :
    (∃ i, ∃ hi : i < c.setup.bufAt.size, c.setup.bufAt[i] = e) ∧ e.1.name = name := by
  unfold findBufByName at h
  have hmem := List.mem_of_find?_eq_some h
  have hsat := List.find?_some h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  exact ⟨⟨i, by simpa using hi, rfl⟩, by simpa using hsat⟩

private theorem findBufByAlloc_mem {c : Ctx} {al : Nat} {e : Buf × Nat × Nat}
    (h : findBufByAlloc c al = some e) :
    (∃ i, ∃ hi : i < c.setup.bufAt.size, c.setup.bufAt[i] = e) ∧ e.2.2 = al := by
  unfold findBufByAlloc at h
  have hmem := List.mem_of_find?_eq_some h
  have hsat := List.find?_some h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  exact ⟨⟨i, by simpa using hi, rfl⟩, by simpa using hsat⟩

private theorem findBufByName_of_idx {c : Ctx}
    (hd : distinctBy c.setup.bufAt (·.1.name) = true)
    {i : Nat} (hi : i < c.setup.bufAt.size) :
    findBufByName c c.setup.bufAt[i].1.name = some c.setup.bufAt[i] := by
  have hmem : c.setup.bufAt[i] ∈ c.setup.bufAt.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  cases hf : findBufByName c c.setup.bufAt[i].1.name with
  | none =>
    unfold findBufByName at hf
    have hnone := List.find?_eq_none.mp hf c.setup.bufAt[i] hmem
    simp at hnone
  | some e =>
    obtain ⟨⟨j, hj, rfl⟩, hnm⟩ := findBufByName_mem hf
    have hij := distinctBy_eq hd hj hi hnm
    subst hij
    rfl

private theorem findBufByAlloc_of_idx {c : Ctx}
    (hd : distinctBy c.setup.bufAt (·.2.2) = true)
    {i : Nat} (hi : i < c.setup.bufAt.size) :
    findBufByAlloc c c.setup.bufAt[i].2.2 = some c.setup.bufAt[i] := by
  have hmem : c.setup.bufAt[i] ∈ c.setup.bufAt.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  cases hf : findBufByAlloc c c.setup.bufAt[i].2.2 with
  | none =>
    unfold findBufByAlloc at hf
    have hnone := List.find?_eq_none.mp hf c.setup.bufAt[i] hmem
    simp at hnone
  | some e =>
    obtain ⟨⟨j, hj, rfl⟩, hal⟩ := findBufByAlloc_mem hf
    have hij := distinctBy_eq hd hj hi hal
    subst hij
    rfl

private theorem findBufIdxByName_go_spec (name : String) :
    ∀ (xs : List (Buf × Nat × Nat)) (k idx : Nat),
    findBufIdxByName.go name xs k = some idx →
    k ≤ idx ∧ ∃ h : idx - k < xs.length, xs[idx - k].1.name = name
  | [], _, _, h => by simp [findBufIdxByName.go] at h
  | e :: rest, k, idx, h => by
    unfold findBufIdxByName.go at h
    split at h
    · rename_i hnm
      cases h
      refine ⟨Nat.le_refl _, by simp, ?_⟩
      simpa using hnm
    · obtain ⟨hle, hlt, hnm⟩ := findBufIdxByName_go_spec name rest (k + 1) idx h
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
      simpa [hsub] using hnm

private theorem findBufIdxByName_spec {c1 : Ctx} {name : String} {idx : Nat}
    (hd : distinctBy c1.setup.bufAt (·.1.name) = true)
    (h : findBufIdxByName c1 name = some idx) :
    ∃ hi : idx < c1.setup.bufAt.size,
      c1.setup.bufAt[idx].1.name = name ∧
      findBufByName c1 name = some c1.setup.bufAt[idx] := by
  unfold findBufIdxByName at h
  obtain ⟨_, hlt, hnm⟩ := findBufIdxByName_go_spec name c1.setup.bufAt.toList 0 idx h
  have hi : idx < c1.setup.bufAt.size := by simpa using hlt
  have hnm' : c1.setup.bufAt[idx].1.name = name := by simpa using hnm
  refine ⟨hi, hnm', ?_⟩
  rw [← hnm']
  exact findBufByName_of_idx hd hi

private structure LayoutFacts (c1 c2 : Ctx) : Prop where
  dist1n : distinctBy c1.setup.bufAt (·.1.name) = true
  dist1a : distinctBy c1.setup.bufAt (·.2.2) = true
  dist2n : distinctBy c2.setup.bufAt (·.1.name) = true
  dist2a : distinctBy c2.setup.bufAt (·.2.2) = true
  sizes1 : ∀ sp al S, c1.sizes.get? (sp, al) = some S → al < equivCanonBase c1 c2
  sizes2 : ∀ sp al S, c2.sizes.get? (sp, al) = some S → al < equivCanonBase c1 c2
  bufMatch : ∀ i (hi : i < c1.setup.bufAt.size) b1 as1 al1,
    c1.setup.bufAt[i] = (b1, as1, al1) →
    ∃ b2 as2 al2,
      findBufByName c2 b1.name = some (b2, as2, al2) ∧
      as1 = as2 ∧
      c1.setup.tgAllocs.contains al1 = false ∧
      c2.setup.tgAllocs.contains al2 = false ∧
      al1 < firstId + c1.setup.mem.allocs.size ∧
      al2 < firstId + c2.setup.mem.allocs.size

private theorem equivLayoutOK_facts {c1 c2 : Ctx} (h : equivLayoutOK c1 c2 = true) :
    LayoutFacts c1 c2 := by
  unfold equivLayoutOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hd1n⟩, hd1a⟩, hd2n⟩, hd2a⟩, hs1⟩, hs2⟩, hbufs⟩, _⟩ := h
  refine ⟨hd1n, hd1a, hd2n, hd2a, ?_, ?_, ?_⟩
  · intro sp al S hk
    rw [List.all_eq_true] at hs1
    have hmem : ((sp, al), S) ∈ c1.sizes.toList := by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
      rwa [Std.HashMap.get?_eq_getElem?] at hk
    simpa using hs1 ((sp, al), S) hmem
  · intro sp al S hk
    rw [List.all_eq_true] at hs2
    have hmem : ((sp, al), S) ∈ c2.sizes.toList := by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
      rwa [Std.HashMap.get?_eq_getElem?] at hk
    simpa using hs2 ((sp, al), S) hmem
  · intro i hi b1 as1 al1 hei
    rw [List.all_eq_true] at hbufs
    have hbi := hbufs i (List.mem_range.mpr hi)
    rw [getElem!_pos c1.setup.bufAt i hi, hei] at hbi
    dsimp only at hbi
    cases hf2 : findBufByName c2 b1.name with
    | none => rw [hf2] at hbi; simp at hbi
    | some e2 =>
      rcases e2 with ⟨b2, as2, al2⟩
      rw [hf2] at hbi
      dsimp only at hbi
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbi
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, has⟩, hnt1⟩, hnt2⟩, hmem⟩ := hbi
      cases hm1 : c1.setup.mem.get? al1 with
      | none => rw [hm1] at hmem; simp at hmem
      | some a1 =>
        cases hm2 : c2.setup.mem.get? al2 with
        | none => rw [hm1, hm2] at hmem; simp at hmem
        | some a2 =>
          exact ⟨b2, as2, al2, rfl, has, hnt1, hnt2, mem_get?_lt hm1, mem_get?_lt hm2⟩

/-! ## `equivInitByte` satisfies `InitOK` on the canonical extended memory -/

private theorem equivInitByte_ok1 {c1 c2 : Ctx} (hl : LayoutFacts c1 c2)
    {m0_1 : Loc → UInt8} (hfix1 : c1.Fixed m0_1) :
    InitOK (equivInitByte c1 c1 (equivCanonBase c1 c2)) c1.isTg
      (equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_1) := by
  intro l d r d' h
  unfold equivInitByte at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
  rename_i hntg
  have hntg' : c1.isTg l = false := by simpa using hntg
  cases hfx : c1.fixedByte l with
  | some v =>
    rw [hfx] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Dag.Sub.refl d, hntg', fun V mf _ => ?_⟩
    have hlt : l.alloc < equivCanonBase c1 c2 := by
      have := fixedByte_lt hfx; unfold equivCanonBase; omega
    have hext : equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_1 l = m0_1 l := by
      unfold equivExtMem; simp [Nat.not_le.mpr hlt]
    rw [hext]
    have h1 := hfix1 l v hfx
    have h2 := (m0_1 l).toNat_lt
    simp only [Arg.val, BitVec.toNat_ofNat]
    omega
  | none =>
    rw [hfx] at h
    cases hci : equivCanonIdx c1 c1 l.alloc with
    | none => rw [hci] at h; exact (throw_ok h).elim
    | some idx =>
      rw [hci] at h
      obtain ⟨hsub, hval⟩ := inputByte_val (dm_ok h)
      refine ⟨hsub, hntg', fun V mf hV => ?_⟩
      rw [hval V (equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_1) mf hV]
      unfold equivCanonIdx at hci
      dsimp only [bind, Option.bind] at hci
      cases hfa : findBufByAlloc c1 l.alloc with
      | none => rw [hfa] at hci; cases hci
      | some e1 =>
        rcases e1 with ⟨b1, as1, al1⟩
        rw [hfa] at hci
        obtain ⟨⟨i, hi, hei⟩, hal1⟩ := findBufByAlloc_mem hfa
        obtain ⟨hidx, hnmIdx, hfIdx⟩ := findBufIdxByName_spec hl.dist1n hci
        have hfb : findBufByName c1 b1.name = some c1.setup.bufAt[i] := by
          have := findBufByName_of_idx hl.dist1n hi
          rw [hei] at this ⊢; exact this
        have heqIdx : c1.setup.bufAt[idx] = c1.setup.bufAt[i] := Option.some.inj (hfIdx.symm.trans hfb)
        have h1lt : l.alloc < equivCanonBase c1 c2 := by
          obtain ⟨_, _, _, _, _, _, _, hl1, _⟩ := hl.bufMatch i hi b1 as1 al1 hei
          subst hal1; unfold equivCanonBase; omega
        have hextL : equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_1 l = m0_1 l := by
          unfold equivExtMem; simp [Nat.not_le.mpr h1lt]
        have hextC : equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_1
            { space := l.space, alloc := equivCanonBase c1 c2 + idx, off := l.off } = m0_1 l := by
          unfold equivExtMem
          simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
            Array.getElem?_eq_getElem hidx, heqIdx, hei]
          subst hal1; rfl
        rw [hextL, hextC]

private theorem equivInitByte_ok2 {c1 c2 : Ctx} (hl : LayoutFacts c1 c2)
    {m0_1 m0_2 : Loc → UInt8} (hfix2 : c2.Fixed m0_2) (hbuf : EquivBufAgree c1 c2 m0_1 m0_2) :
    InitOK (equivInitByte c1 c2 (equivCanonBase c1 c2)) c2.isTg
      (equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_2) := by
  intro l d r d' h
  unfold equivInitByte at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
  rename_i hntg
  have hntg' : c2.isTg l = false := by simpa using hntg
  cases hfx : c2.fixedByte l with
  | some v =>
    rw [hfx] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Dag.Sub.refl d, hntg', fun V mf _ => ?_⟩
    have hlt : l.alloc < equivCanonBase c1 c2 := by
      have := fixedByte_lt hfx; unfold equivCanonBase; omega
    have hext : equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_2 l = m0_2 l := by
      unfold equivExtMem; simp [Nat.not_le.mpr hlt]
    rw [hext]
    have h1 := hfix2 l v hfx
    have h2 := (m0_2 l).toNat_lt
    simp only [Arg.val, BitVec.toNat_ofNat]
    omega
  | none =>
    rw [hfx] at h
    cases hci : equivCanonIdx c1 c2 l.alloc with
    | none => rw [hci] at h; exact (throw_ok h).elim
    | some idx =>
      rw [hci] at h
      obtain ⟨hsub, hval⟩ := inputByte_val (dm_ok h)
      refine ⟨hsub, hntg', fun V mf hV => ?_⟩
      rw [hval V (equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_2) mf hV]
      unfold equivCanonIdx at hci
      dsimp only [bind, Option.bind] at hci
      cases hfa : findBufByAlloc c2 l.alloc with
      | none => rw [hfa] at hci; cases hci
      | some e2 =>
        rcases e2 with ⟨b2, as2, al2⟩
        rw [hfa] at hci
        obtain ⟨⟨j, hj, hej⟩, hal2⟩ := findBufByAlloc_mem hfa
        obtain ⟨hidx, hnmIdx, hfIdx⟩ := findBufIdxByName_spec hl.dist1n hci
        rcases hbuf1 : c1.setup.bufAt[idx] with ⟨b1, as1, al1⟩
        obtain ⟨b2', as2', al2', hf2', _, _, _, _, hl2'⟩ := hl.bufMatch idx hidx b1 as1 al1 hbuf1
        rw [hbuf1] at hnmIdx hfIdx
        dsimp only at hnmIdx
        rw [hnmIdx] at hf2'
        have hfb2 : findBufByName c2 b2.name = some (b2, as2, al2) := by
          have := findBufByName_of_idx hl.dist2n hj
          rwa [hej] at this
        have heq2 : (b2', as2', al2') = (b2, as2, al2) := Option.some.inj (hf2'.symm.trans hfb2)
        have h2lt : l.alloc < equivCanonBase c1 c2 := by
          rcases heq2 with ⟨rfl, rfl, rfl⟩
          subst hal2; unfold equivCanonBase; omega
        have hextL : equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_2 l = m0_2 l := by
          unfold equivExtMem; simp [Nat.not_le.mpr h2lt]
        have hextC : equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_2
            { space := l.space, alloc := equivCanonBase c1 c2 + idx, off := l.off } =
            m0_1 { l with alloc := al1 } := by
          unfold equivExtMem
          simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
            Array.getElem?_eq_getElem hidx, hbuf1]
        rw [hextL, hextC]
        rw [← hnmIdx] at hfb2
        have hag := hbuf b1 as1 al1 b2 as2 al2 (by rwa [hnmIdx]) hfb2 l.space l.off
        subst hal2
        exact congrArg UInt8.toNat hag

private theorem dag_cons_equivExtMem {c1 : Ctx} {base : Nat} {d : Dag} {V : Nat → PBV}
    {m0_1 m0_2 mf : Loc → UInt8}
    (hin : ∀ k l, d.inputs.get? k = some l → base ≤ l.alloc)
    (hV : d.Cons V (equivExtMem c1 base m0_1 m0_1) mf) :
    d.Cons V (equivExtMem c1 base m0_1 m0_2) mf := by
  intro k hk
  obtain ⟨c1w, c2op, c3in, c4out, c5opq⟩ := hV k hk
  refine ⟨c1w, c2op, fun l hl => ?_, c4out, c5opq⟩
  have hge := hin k l hl
  have heq : equivExtMem c1 base m0_1 m0_2 l = equivExtMem c1 base m0_1 m0_1 l := by
    unfold equivExtMem; simp [hge]
  rw [heq]
  exact c3in l hl

/-! ## Framing `RunFp` over `P` containing `InB` -/

private theorem runFp_pred_frame {σ T C R' : Type} {B R W P : Loc → Prop}
    {K : Kernel σ Loc UInt8 Nat T C R' Nat} {S0 : Nat → σ} {m1 m2 : Loc → UInt8}
    {fin1 : Config σ Loc UInt8 Nat} (h : RunFp B R W K S0 m1 fin1)
    (hBP : ∀ a, B a → P a) (hag : ∀ a, P a → m2 a = m1 a) :
    ∃ m2', RunFp B R W K S0 m2 (fin1.1, m2') ∧ ∀ a, P a → m2' a = fin1.2 a := by
  induction h generalizing m2 with
  | @last S0 m1 c hx hh hrf hin hR hW =>
    obtain ⟨m2', hx2, hm2⟩ := xstar_frame K hx (fun i hi a hr => hag a (hBP a (hin i hi a (.inr hr))))
    refine ⟨m2', .last ⟨c.S, m2', c.H⟩ hx2 hh
      ((raceFree_mem_indep K S0 m1 m2 c.H).mp hrf)
      (fun i hi a ha => hin i hi a (ha.imp (hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr
        (hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr))
      (fun i hi a hr => hR i hi a ((hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr hr))
      (fun i hi a hw => hW i hi a ((hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr hw)),
      fun a hpa => ?_⟩
    by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a
    · exact (hm2 a).1 hw
    · obtain ⟨h1, h2⟩ := (hm2 a).2 (fun i hi h => hw ⟨i, hi, h⟩)
      dsimp only; rw [h1, h2]; exact hag a hpa
  | @next S0 m1 fin1 c t hx hb hrf hin hR hW _ ih =>
    obtain ⟨m2', hx2, hm2⟩ := xstar_frame K hx (fun i hi a hr => hag a (hBP a (hin i hi a (.inr hr))))
    have hag_mid : ∀ a, P a → m2' a = c.m a := by
      intro a hpa
      by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a
      · exact (hm2 a).1 hw
      · obtain ⟨h1, h2⟩ := (hm2 a).2 (fun i hi h => hw ⟨i, hi, h⟩)
        rw [h1, h2]; exact hag a hpa
    obtain ⟨m2f, hrest2, hmf⟩ := ih hag_mid
    exact ⟨m2f, .next ⟨c.S, m2', c.H⟩ t hx2 hb
      ((raceFree_mem_indep K S0 m1 m2 c.H).mp hrf)
      (fun i hi a ha => hin i hi a (ha.imp (hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr
        (hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr))
      (fun i hi a hr => hR i hi a ((hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr hr))
      (fun i hi a hw => hW i hi a ((hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr hw))
      hrest2, hmf⟩

private theorem runFp_pred_frame_exact {σ T C R' : Type} {B R W P : Loc → Prop}
    {K : Kernel σ Loc UInt8 Nat T C R' Nat} {S0 : Nat → σ} {m1 m2 : Loc → UInt8}
    {fin1 : Config σ Loc UInt8 Nat} (h : RunFp B R W K S0 m1 fin1)
    (hBP : ∀ a, B a → P a) (hag : ∀ a, P a → m2 a = m1 a) :
    ∃ m2', RunFp B R W K S0 m2 (fin1.1, m2') ∧
      (∀ a, P a → m2' a = fin1.2 a) ∧ (∀ a, ¬ P a → m2' a = m2 a) := by
  induction h generalizing m2 with
  | @last S0 m1 c hx hh hrf hin hR hW =>
    obtain ⟨m2', hx2, hm2⟩ := xstar_frame K hx (fun i hi a hr => hag a (hBP a (hin i hi a (.inr hr))))
    refine ⟨m2', .last ⟨c.S, m2', c.H⟩ hx2 hh
      ((raceFree_mem_indep K S0 m1 m2 c.H).mp hrf)
      (fun i hi a ha => hin i hi a (ha.imp (hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr
        (hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr))
      (fun i hi a hr => hR i hi a ((hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr hr))
      (fun i hi a hw => hW i hi a ((hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr hw)),
      fun a hpa => ?_, fun a hnpa => ?_⟩
    · by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a
      · exact (hm2 a).1 hw
      · obtain ⟨h1, h2⟩ := (hm2 a).2 (fun i hi h => hw ⟨i, hi, h⟩)
        dsimp only; rw [h1, h2]; exact hag a hpa
    · have hnw : ∀ i ∈ K.ids, ¬ HWrites K S0 m1 i (c.H i) a :=
        fun i hi hw => hnpa (hBP a (hin i hi a (.inl hw)))
      exact ((hm2 a).2 hnw).1
  | @next S0 m1 fin1 c t hx hb hrf hin hR hW _ ih =>
    obtain ⟨m2', hx2, hm2⟩ := xstar_frame K hx (fun i hi a hr => hag a (hBP a (hin i hi a (.inr hr))))
    have hag_mid : ∀ a, P a → m2' a = c.m a := by
      intro a hpa
      by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a
      · exact (hm2 a).1 hw
      · obtain ⟨h1, h2⟩ := (hm2 a).2 (fun i hi h => hw ⟨i, hi, h⟩)
        rw [h1, h2]; exact hag a hpa
    have hnp_mid : ∀ a, ¬ P a → m2' a = m2 a := by
      intro a hnpa
      have hnw : ∀ i ∈ K.ids, ¬ HWrites K S0 m1 i (c.H i) a :=
        fun i hi hw => hnpa (hBP a (hin i hi a (.inl hw)))
      exact ((hm2 a).2 hnw).1
    obtain ⟨m2f, hrest2, hmfP, hmfNP⟩ := ih hag_mid
    exact ⟨m2f, .next ⟨c.S, m2', c.H⟩ t hx2 hb
      ((raceFree_mem_indep K S0 m1 m2 c.H).mp hrf)
      (fun i hi a ha => hin i hi a (ha.imp (hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr
        (hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr))
      (fun i hi a hr => hR i hi a ((hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr hr))
      (fun i hi a hw => hW i hi a ((hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr hw))
      hrest2, hmfP, fun a hnpa => (hmfNP a hnpa).trans (hnp_mid a hnpa)⟩

/-! ## `groupsFromWith` and `symLaunchWith` soundness -/

private theorem groupsFromWith_runs_fp (M : Type) [Inhabited M] {c : Ctx}
    {init : Loc → DM Arg} (hcap : 0 < c.cap)
    (hS : ∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63) {m0 : Loc → UInt8}
    (hinit : InitOK init c.isTg m0) :
    ∀ (n g : Nat) (r : GRes) (fps : Array Fp) (d : Dag) (res : GRes) (fps' : Array Fp) (d' : Dag),
    (groupsFromWith c { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } init n g r fps).run d =
      .ok ((res, fps'), d') →
    d.Sub d' ∧ (∀ o ∈ r.obls, o ∈ res.obls) ∧ fps'.size = fps.size + n ∧
    (∀ i, i < fps.size → fps'[i]! = fps[i]!) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ Mm, MemOK V m0 c.isTg r.mem.get? Mm →
    ∃ ms : Nat → Loc → UInt8, ms g = Mm ∧ MemOK V m0 c.isTg res.mem.get? (ms (g + n)) ∧
      (∀ k, g ≤ k → k < g + n → ∃ fin, fin.2 = ms (k + 1) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap })
          (FpR V fps'[fps.size + (k - g)]!) (FpW V fps'[fps.size + (k - g)]!)
          (c.kernelOf M k) (c.start M k) (ms k) fin ∧
        ∀ j < groupSize c.groups[k]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
  | 0, g, r, fps, d, res, fps', d', h => by
    simp only [groupsFromWith] at h
    obtain ⟨he, rfl⟩ := pure_ok h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨Dag.Sub.refl _, fun _ h => h, by simp, fun _ _ => rfl,
      fun V mf _ _ Mm hm => ⟨fun _ => Mm, rfl, hm, fun k h1 h2 => by omega⟩⟩
  | n + 1, g, r, fps, d, res, fps', d', h => by
    rw [groupsFromWith] at h
    split at h
    rotate_left
    · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
    rename_i ths hg
    obtain ⟨_, _, h0, h⟩ := dm_bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h0
    obtain ⟨r', d2, h2, h3⟩ := dm_bind_ok h
    obtain ⟨hsz, hthok⟩ := groupThreads_ok hg
    obtain ⟨hsub2, hob2, hsem2⟩ := runFrom_sim (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS
      hinit _ _ _ _ _ _ _ _ _ _ h2
    obtain ⟨hsub3, hob3, hfsz3, hfpre3, hsem3⟩ :=
      groupsFromWith_runs_fp M hcap hS hinit n _ _ _ _ _ _ _ h3
    have hfsz : fps'.size = fps.size + (n + 1) := by
      simp only [Array.size_push] at hfsz3; omega
    have hfpre : ∀ i, i < fps.size → fps'[i]! = fps[i]! := by
      intro i hi
      have h1 := hfpre3 i (by simp; omega)
      rw [h1, getElem!_pos (fps.push r'.fp) i (by simp; omega), Array.getElem_push_lt hi,
        getElem!_pos fps i hi]
    have hfg : fps'[fps.size]! = r'.fp := by
      have h1 := hfpre3 fps.size (by simp)
      rw [h1, getElem!_pos (fps.push r'.fp) fps.size (by simp), Array.getElem_push_eq]
    refine ⟨hsub2.trans hsub3, fun o ho => hob3 o (hob2 o ho), hfsz, hfpre,
      fun V mf hV hobl Mm hm => ?_⟩
    obtain ⟨fin, hfin, hdone, hmem⟩ := (hsem2 V mf (hV.mono hsub3)).2 (fun o ho => hobl o (hob3 o ho))
      (c.cthread g) Mm (fun j hj => hthok V j hj) (memOK_dropTg hm)
    obtain ⟨ms, hms, hmsl, hgr⟩ := hsem3 V mf hV hobl fin.2 hmem
    refine ⟨fun k => if k = g then Mm else ms k, by simp, ?_, fun k hk1 hk2 => ?_⟩
    · have : ¬ g + (n + 1) = g := by omega
      simp only [this, ite_false]
      rw [show g + (n + 1) = g + 1 + n by omega]
      exact hmsl
    · by_cases hkg : k = g
      · subst hkg
        refine ⟨fin, by simp [hms], ?_, ?_⟩
        · simp only [ite_true, Nat.sub_self, Nat.add_zero, hfg]
          rw [hsz] at hfin
          exact hfin
        · intro j hj
          exact hdone j (by omega)
      · obtain ⟨fin', h1', h2', h3'⟩ := hgr k (by omega) (by omega)
        have : ¬ k + 1 = g := by omega
        have hidx : (fps.push r'.fp).size + (k - (g + 1)) = fps.size + (k - g) := by
          simp only [Array.size_push]; omega
        rw [hidx] at h2'
        simp only [hkg, this, ite_false]
        exact ⟨fin', h1', h2', h3'⟩

private theorem symLaunchWith_parts {c : Ctx} {init : Loc → DM Arg} {d d' : Dag} {res : GRes}
    (h : (symLaunchWith c init).run d = .ok (res, d')) :
    0 < c.cap ∧ (∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63) ∧
    ((∃ th0, c.symThreads = .ok th0 ∧
      (runGroup c.code { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } init th0).run d = .ok (res, d') ∧
      (c.groups.size ≠ 1 → res.intervals = 1 ∧ res.usedColl = false)) ∨
     ∃ r1 d1 fps robs, (groupsFromWith c { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } init
       c.groups.size 0 { mem := {}, obls := #[], intervals := 0 } #[]).run d = .ok ((r1, fps), d1) ∧
       (c.crossRaceCheck fps).run d1 = .ok (robs, d') ∧
       res = { r1 with obls := r1.obls ++ robs }) := by
  unfold symLaunchWith at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
  rename_i hcap
  split at h
  rotate_left
  · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
  rename_i hsz
  have hS : ∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63 := by
    intro k S hk
    simp only [List.all_eq_true, decide_eq_true_eq] at hsz
    exact hsz (k, S) (by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
      rwa [Std.HashMap.get?_eq_getElem?] at hk)
  refine ⟨Nat.pos_of_ne_zero hcap, hS, ?_⟩
  split at h
  · obtain ⟨⟨r1, fps⟩, d1, h1, k1⟩ := dm_bind_ok h
    dsimp only at k1
    obtain ⟨robs, d2, hcr, k2⟩ := dm_bind_ok k1
    obtain ⟨rfl, rfl⟩ := pure_ok k2
    exact .inr ⟨r1, d1, fps, robs, h1, hcr, rfl⟩
  · left
    split at h
    · rename_i ths hths
      obtain ⟨_, _, h0, k0⟩ := dm_bind_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok h0
      obtain ⟨r, d4, h4, k4⟩ := dm_bind_ok k0
      split at k4
      · obtain ⟨_, _, h0, -⟩ := dm_bind_ok k4; exact (throw_ok h0).elim
      rename_i hint
      obtain ⟨rfl, rfl⟩ := pure_ok k4
      refine ⟨ths, hths, h4, fun hne => ?_⟩
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true,
        not_and, not_or] at hint
      have h1 := hint hne
      exact ⟨Classical.byContradiction h1.1, Bool.eq_false_iff.mpr h1.2⟩
    · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim

private theorem launchWith_runs_fp {c : Ctx} {init : Loc → DM Arg} {res : GRes} {d d' : Dag}
    (M : Type) [Inhabited M] (h : (symLaunchWith c init).run d = .ok (res, d'))
    {m0 : Loc → UInt8} (hinit : InitOK init c.isTg m0) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
      ∃ (ms' : Nat → Loc → UInt8) (Rg Wg : Nat → Loc → Prop),
        ms' 0 = m0 ∧ MemOK V m0 c.isTg res.mem.get? (ms' c.groups.size) ∧
        ∀ g < c.groups.size, ∃ fin, fin.2 = ms' (g + 1) ∧
          RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
            (c.kernelOf M g) (c.start M g) (ms' g) fin ∧
          ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
  obtain ⟨hcap, hS, hcase⟩ := symLaunchWith_parts h
  rcases hcase with ⟨th0, hth, hrg, hint⟩ | ⟨r1, d1, fps, robs, hgs, hcr, rfl⟩
  rotate_left
  · obtain ⟨hsub, -, hfsz, -, hsem⟩ :=
      groupsFromWith_runs_fp M hcap hS hinit _ _ _ _ _ _ _ _ hgs
    obtain ⟨hsubCr, _⟩ := crossRaceCheck_disjoint (m0 := m0) hcr
    refine ⟨hsub.trans hsubCr, fun V mf hV hobl => ?_⟩
    obtain ⟨ms, hms, hmem, hgr⟩ := hsem V mf (hV.mono hsubCr)
      (fun o ho => hobl o (Array.mem_append.mpr (.inl ho))) m0 (fun l => by
        simp [Std.HashMap.get?_eq_getElem?])
    refine ⟨ms, fun g => FpR V fps[g]!, fun g => FpW V fps[g]!, hms, by simpa using hmem, fun g hg => ?_⟩
    obtain ⟨fin, hf1, hf2, hf3⟩ := hgr g (Nat.zero_le _) (by omega)
    simp only [Array.size_empty, Nat.sub_zero, Nat.zero_add] at hf2
    exact ⟨fin, hf1, hf2, hf3⟩
  · obtain ⟨hsz, hthok⟩ := symThreads_ok hth
    rw [pairs_length] at hsz
    by_cases hG : c.groups.size = 1
    · obtain ⟨hsub, -, hsem⟩ := runFrom_sim (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS hinit
        _ _ _ _ _ _ _ _ _ _ hrg
      refine ⟨hsub, fun V mf hV hobl => ?_⟩
      obtain ⟨fin0, hr0, hdone0, hmem0⟩ := (hsem V mf hV).2 hobl c.thAt m0
        (fun j hj => hthok V j hj) (fun l => by
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
          intro _; trivial)
      have hn : th0.size = groupSize c.groups[0]! := by
        rw [hsz, sum_one groupSize (by simpa using hG), getElem!_pos c.groups 0 (by omega)]; rfl
      rw [hn] at hr0 hdone0
      obtain ⟨fin0', hr0', h20, h10⟩ := runFp_congr hr0 (c.start M 0) (fun i hi => by
        have hi : i < groupSize c.groups[0]! := by simpa [kernel] using hi
        have := thAt_eq c (g := 0) (j := i) (by omega)
          (by rwa [getElem!_pos c.groups 0 (by omega)] at hi)
        simp only [List.take_zero, List.sum_nil, Nat.zero_add] at this
        rw [this]; rfl)
      have hInB : InB { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } =
          InB { sizes := c.sizes, cap := c.cap } := funext fun _ => rfl
      refine ⟨fun g => if g = 0 then m0 else fin0.2, fun _ => FpR V res.fp, fun _ => FpW V res.fp,
        rfl, by simpa [hG] using hmem0, fun g hg => ?_⟩
      have hg0 : g = 0 := by omega
      subst hg0
      refine ⟨fin0', by simp [h20], by simpa [Ctx.kernelOf, hInB] using hr0', fun j hj => ?_⟩
      rw [h10 j (by simpa [kernel] using hj)]
      exact hdone0 j hj
    · obtain ⟨hsub, hsim⟩ := runGroup_blocks (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS hinit hrg
        (hint hG).1 (hint hG).2
      refine ⟨hsub, fun V mf hV hobl => ?_⟩
      obtain ⟨ms', Rg, Wg, h0, hmem, _, hblk⟩ := hsim V mf hV hobl c.thAt m0
        (fun j hj => hthok V j hj) (memOK_init V m0 c.isTg) (c.groups.toList.map groupSize) hsz.symm
      simp only [List.length_map, Array.length_toList] at hmem
      refine ⟨ms', Rg, Wg, h0, hmem, fun g hg => ?_⟩
      obtain ⟨fin, h2, hr, hdone⟩ := hblk g (by simpa using hg)
      have hn : (c.groups.toList.map groupSize)[g]'(by simpa using hg) = groupSize c.groups[g]! := by
        simp [getElem!_pos c.groups g hg]
      rw [hn] at hr hdone
      obtain ⟨fin', hr', h2', h1⟩ := runFp_congr hr (c.start M g) (fun i hi => by
        have hi : i < groupSize c.groups[g]! := by simpa [kernel] using hi
        have := thAt_eq c (g := g) (j := i) hg (by rwa [getElem!_pos c.groups g hg] at hi)
        rw [this]; rfl)
      refine ⟨fin', by rw [h2', h2], hr', fun j hj => ?_⟩
      rw [h1 j (by simpa [kernel] using hj)]
      exact hdone j hj

/-! ## `equivPairs` membership and `finalByteWith` evaluation -/

private theorem equivPairs_step_mem (f : Loc → Option (Loc × Loc)) :
    ∀ (xs : List (Loc × Arg)) (arr : Array (Loc × Loc)) (seen : Std.HashSet (Loc × Loc)),
    (∀ p, p ∈ arr ↔ p ∈ seen) →
    let step (acc : Array (Loc × Loc) × Std.HashSet (Loc × Loc)) (p : Option (Loc × Loc)) :
        Array (Loc × Loc) × Std.HashSet (Loc × Loc) :=
      match p with
      | none => acc
      | some pair =>
        if acc.2.contains pair then acc else (acc.1.push pair, acc.2.insert pair)
    let res := xs.foldl (fun acc (l, _) => step acc (f l)) (arr, seen)
    (∀ p, p ∈ res.1 ↔ p ∈ res.2) ∧
    (∀ p ∈ arr, p ∈ res.1) ∧
    (∀ kv ∈ xs, ∀ pair, f kv.1 = some pair → pair ∈ res.1)
  | [], arr, seen, hinv =>
    ⟨hinv, fun _ h => h, fun _ h => by simp at h⟩
  | (l0, v0) :: rest, arr, seen, hinv => by
    dsimp only [List.foldl_cons]
    cases hf0 : f l0 with
    | none =>
      obtain ⟨h1, h2, h3⟩ := equivPairs_step_mem f rest arr seen hinv
      refine ⟨h1, h2, fun kv hkv pair hp => ?_⟩
      rcases List.mem_cons.mp hkv with rfl | hrest
      · rw [hf0] at hp; cases hp
      · exact h3 kv hrest pair hp
    | some p0 =>
      by_cases hcond : seen.contains p0 = true
      · simp only [hcond, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := equivPairs_step_mem f rest arr seen hinv
        refine ⟨h1, h2, fun kv hkv pair hp => ?_⟩
        rcases List.mem_cons.mp hkv with rfl | hrest
        · rw [hf0] at hp; cases hp
          exact h2 p0 ((hinv p0).mpr (Std.HashSet.mem_iff_contains.mpr hcond))
        · exact h3 kv hrest pair hp
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hinv' : ∀ p, p ∈ arr.push p0 ↔ p ∈ seen.insert p0 := by
          intro p
          rw [Array.mem_push, Std.HashSet.mem_insert, hinv p]
          simp only [beq_iff_eq]
          exact ⟨fun h => h.elim Or.inr (fun e => Or.inl e.symm),
                 fun h => h.elim (fun e => Or.inr e.symm) Or.inl⟩
        obtain ⟨h1, h2, h3⟩ := equivPairs_step_mem f rest (arr.push p0) (seen.insert p0) hinv'
        refine ⟨h1, fun p hp => h2 p (Array.mem_push.mpr (.inl hp)), fun kv hkv pair hp => ?_⟩
        rcases List.mem_cons.mp hkv with rfl | hrest
        · rw [hf0] at hp; cases hp
          exact h2 p0 (Array.mem_push.mpr (.inr rfl))
        · exact h3 kv hrest pair hp

theorem equivPairs_mem {c1 c2 : Ctx} {uncompared : List String} {res1 res2 : GRes}
    {l1 l2 : Loc}
    (hp1 : comparedPairOf1 c1 c2 uncompared l1 = some (l1, l2))
    (hp2 : comparedPairOf2 c1 c2 uncompared l2 = some (l1, l2)) :
    (res1.mem.get? l1 ≠ none ∨ res2.mem.get? l2 ≠ none) →
    (l1, l2) ∈ equivPairs c1 c2 uncompared res1 res2 := by
  intro hmem
  unfold equivPairs
  have hinv0 : ∀ p, p ∈ (#[] : Array (Loc × Loc)) ↔ p ∈ ({} : Std.HashSet (Loc × Loc)) := fun _ => by simp
  obtain ⟨h1a, _, h3a⟩ := equivPairs_step_mem (comparedPairOf1 c1 c2 uncompared) res1.mem.toList #[] {} hinv0
  obtain ⟨_, h2b, h3b⟩ := equivPairs_step_mem (comparedPairOf2 c1 c2 uncompared) res2.mem.toList _ _ h1a
  rcases hmem with h1 | h2
  · cases hg : res1.mem.get? l1 with
    | none => exact (h1 hg).elim
    | some v =>
      have hin : (l1, v) ∈ res1.mem.toList := by
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]
        exact hg
      exact h2b (l1, l2) (h3a (l1, v) hin (l1, l2) hp1)
  · cases hg : res2.mem.get? l2 with
    | none => exact (h2 hg).elim
    | some v =>
      have hin : (l2, v) ∈ res2.mem.toList := by
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]
        exact hg
      exact h3b (l2, v) hin (l1, l2) hp2

private theorem finalByteWith_val {init : Loc → DM Arg} {tg : Loc → Bool} {res : GRes}
    {m0 : Loc → UInt8} (hinit : InitOK init tg m0) {l : Loc} {d d' : Dag} {a : Arg}
    (h : (finalByteWith init res l).run d = .ok (a, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ M, MemOK V m0 tg res.mem.get? M →
      tg l = false → (a.val V 8).toNat = (M l).toNat := by
  unfold finalByteWith at h
  cases hg : res.mem.get? l with
  | some b =>
    rw [hg] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Dag.Sub.refl _, fun V mf _ M hM _ => ?_⟩
    have := hM l; rw [hg] at this; exact this.symm
  | none =>
    rw [hg] at h
    obtain ⟨hs, _, hv⟩ := hinit l d a d' h
    refine ⟨hs, fun V mf hV M hM hnt => ?_⟩
    have := hM l; rw [hg] at this
    rw [hv V mf hV, this hnt]

private theorem mapM_equiv_eq {c1 c2 : Ctx} {init1 init2 : Loc → DM Arg} {res1 res2 : GRes}
    {m1_0 m2_0 : Loc → UInt8}
    (hinit1 : InitOK init1 c1.isTg m1_0) (hinit2 : InitOK init2 c2.isTg m2_0) :
    ∀ (ps : List (Loc × Loc)) (d d' : Dag) (eqs : List Arg),
    (ps.mapM fun (l1, l2) => do
      let b1 ← finalByteWith init1 res1 l1
      let b2 ← finalByteWith init2 res2 l2
      dm (·.eq 8 b1 b2)).run d = .ok (eqs, d') →
    d.Sub d' ∧
    ∀ V mf, d'.Cons V m1_0 mf → d'.Cons V m2_0 mf → (∀ e ∈ eqs, holds V e) →
      ∀ M1 M2, MemOK V m1_0 c1.isTg res1.mem.get? M1 → MemOK V m2_0 c2.isTg res2.mem.get? M2 →
      ∀ p ∈ ps, c1.isTg p.1 = false → c2.isTg p.2 = false → M1 p.1 = M2 p.2
  | [], d, d', eqs, h => by
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ _ _ hp => by simp at hp⟩
  | (l1, l2) :: rest, d, d', eqs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨e0, d1, h1, h2⟩ := dm_bind_ok h
    obtain ⟨b1, d0a, hb1, h1⟩ := dm_bind_ok h1
    obtain ⟨b2, d0b, hb2, heq0⟩ := dm_bind_ok h1
    obtain ⟨restEqs, d2, hrest, hpure⟩ := dm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok hpure
    obtain ⟨sb1, vb1⟩ := finalByteWith_val hinit1 hb1
    obtain ⟨sb2, vb2⟩ := finalByteWith_val hinit2 hb2
    obtain ⟨seq, veq⟩ := eq_val (dm_ok heq0)
    obtain ⟨sr, vr⟩ := mapM_equiv_eq hinit1 hinit2 rest d1 d2 restEqs hrest
    refine ⟨sb1.trans (sb2.trans (seq.trans sr)), fun V mf hV1 hV2 hall M1 M2 hM1 hM2 p hp hnt1 hnt2 => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · have he0 : holds V e0 := hall e0 List.mem_cons_self
      have hbv := (veq V m1_0 mf (hV1.mono sr)).mp he0
      have hv1 := vb1 V mf (hV1.mono (sb2.trans (seq.trans sr))) M1 hM1 hnt1
      have hv2 := vb2 V mf (hV2.mono (seq.trans sr)) M2 hM2 hnt2
      have hnat : (M1 l1).toNat = (M2 l2).toNat := by
        rw [← hv1, ← hv2, hbv]
      exact UInt8.toNat_inj.mp hnat
    · exact vr V mf hV1 hV2 (fun e he => hall e (List.mem_cons_of_mem _ he)) M1 M2 hM1 hM2 p hp' hnt1 hnt2

private theorem mapM_imp_val_eq (pre : Arg) :
    ∀ (gs : List Arg) (d d' : Dag) (sgs : List Arg),
    (gs.mapM (fun g => dm (·.imp pre g))).run d = .ok (sgs, d') →
    d.Sub d' ∧ sgs.length = gs.length ∧
    ∀ V m0 mf, d'.Cons V m0 mf → ∀ k (h1 : k < gs.length) (h2 : k < sgs.length),
      (holds V sgs[k] ↔ (holds V pre → holds V gs[k]))
  | [], d, d', sgs, h => by
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨Dag.Sub.refl _, rfl, fun _ _ _ _ _ h1 => by simp at h1⟩
  | g :: gs, d, d', sgs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨sg, d1, h1, h2⟩ := dm_bind_ok h
    obtain ⟨sgs', d2, h3, h4⟩ := dm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨s1, v1⟩ := imp_val (dm_ok h1)
    obtain ⟨s2, hl2, v2⟩ := mapM_imp_val_eq pre gs d1 d2 sgs' h3
    refine ⟨s1.trans s2, by simp [hl2], fun V m0 mf hV k h1' h2' => ?_⟩
    cases k with
    | zero => exact v1 V m0 mf (hV.mono s2)
    | succ k' => exact v2 V m0 mf hV k' (by simpa using h1') (by simpa using h2')

private theorem symEquiv_parts {c1 c2 : Ctx} {uncompared : List String} {s : EquivSym}
    (hs : symEquiv c1 c2 uncompared = .ok s)
    {m0_1 m0_2 : Loc → UInt8} (hfix1 : c1.Fixed m0_1) (hfix2 : c2.Fixed m0_2)
    (hbuf : EquivBufAgree c1 c2 m0_1 m0_2) :
    ∃ d1 d2 d3,
      equivLayoutOK c1 c2 = true ∧
      s.canonBase = equivCanonBase c1 c2 ∧
      (equivReqsPart c1 s.canonBase).run default = .ok ((s.reqs, s.nReq), s.specDag) ∧
      (symLaunchWith c1 (equivInitByte c1 c1 s.canonBase)).run s.specDag = .ok (s.res1, d1) ∧
      (symLaunchWith c2 (equivInitByte c1 c2 s.canonBase)).run d1 = .ok (s.res2, d2) ∧
      d2.Sub d3 ∧ d3.Sub s.dag ∧
      s.outPairs = equivPairs c1 c2 uncompared s.res1 s.res2 ∧
      ∀ V mf,
        s.dag.Cons V (equivExtMem c1 s.canonBase m0_1 m0_1) mf →
        s.dag.Cons V (equivExtMem c1 s.canonBase m0_1 m0_2) mf →
        ((holds V s.goal ∨ ∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]!) →
          (∀ x ∈ s.reqs.toList, holds V x) →
          (∀ o ∈ s.res1.obls.toList, holds V o.1) ∧
          (∀ o ∈ s.res2.obls.toList, holds V o.1) ∧
          ∀ M1 M2,
            MemOK V (equivExtMem c1 s.canonBase m0_1 m0_1) c1.isTg s.res1.mem.get? M1 →
            MemOK V (equivExtMem c1 s.canonBase m0_1 m0_2) c2.isTg s.res2.mem.get? M2 →
            ∀ p ∈ s.outPairs, c1.isTg p.1 = false → c2.isTg p.2 = false → M1 p.1 = M2 p.2) := by
  unfold symEquiv at hs
  split at hs
  · rename_i s0 d h
    cases hs
    unfold symEquivM at h
    split at h
    rotate_left
    · obtain ⟨_, _, hthrow, -⟩ := dm_bind_ok h; exact (throw_ok hthrow).elim
    rename_i hlay
    have hlf := equivLayoutOK_facts hlay
    have hinit1 := equivInitByte_ok1 hlf hfix1
    have hinit2 := equivInitByte_ok2 hlf hfix2 hbuf
    obtain ⟨⟨reqs, nReq⟩, d0, h0, k1⟩ := dm_bind_ok h
    dsimp only at k1
    obtain ⟨sd, d0', hg, k2⟩ := dm_bind_ok k1
    obtain ⟨rfl, rfl⟩ := get_ok hg
    obtain ⟨res1, d1, h1, k3⟩ := dm_bind_ok k2
    obtain ⟨res2, d2, h2, k4⟩ := dm_bind_ok k3
    obtain ⟨eqs, d3, h3, k5⟩ := dm_bind_ok k4
    obtain ⟨pre, d4, h4, k6⟩ := dm_bind_ok k5
    obtain ⟨obl, d5, h5, k7⟩ := dm_bind_ok k6
    obtain ⟨post, d6, h6, k8⟩ := dm_bind_ok k7
    obtain ⟨concl, d7, h7, k9⟩ := dm_bind_ok k8
    obtain ⟨goal, d8, h8, k10⟩ := dm_bind_ok k9
    obtain ⟨sgs, d9, h9, k11⟩ := dm_bind_ok k10
    obtain ⟨hx, rfl⟩ := pure_ok k11
    subst hx
    obtain ⟨s3, veqs⟩ := mapM_equiv_eq hinit1 hinit2 (equivPairs c1 c2 uncompared res1 res2).toList d2 d3 eqs h3
    obtain ⟨s4, v4⟩ := all_val (dm_ok h4)
    obtain ⟨s5, v5⟩ := all_val (dm_ok h5)
    obtain ⟨s6, v6⟩ := all_val (dm_ok h6)
    obtain ⟨s7, v7⟩ := and1_val (dm_ok h7)
    obtain ⟨s8, v8⟩ := imp_val (dm_ok h8)
    obtain ⟨s9, hlen9, v9⟩ := mapM_imp_val_eq pre _ d8 d9 sgs h9
    have sTail : d3.Sub d9 := s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))
    let m1e := equivExtMem c1 (equivCanonBase c1 c2) m0_1 m0_1
    refine ⟨d1, d2, d3, hlay, rfl, h0, h1, h2, s3, sTail, rfl, fun V mf hV1 hV2 hvalid hreq => ?_⟩
    have c8 := hV1.mono s9
    have c7 := c8.mono s8
    have c6 := c7.mono s7
    have c5 := c6.mono s6
    have c4 := c5.mono s5
    have hpre : holds V pre := (v4 V m1e mf c4).mpr hreq
    have hall : (∀ o ∈ res1.obls.toList, holds V o.1) ∧
        (∀ o ∈ res2.obls.toList, holds V o.1) ∧
        (∀ e ∈ eqs, holds V e) := by
      rcases hvalid with hgoal | hslices
      · have hc := (v7 V m1e mf c7).mp ((v8 V m1e mf c8).mp hgoal hpre)
        have hob := (v5 V m1e mf c5).mp hc.1
        have hpo := (v6 V m1e mf c6).mp hc.2
        refine ⟨fun o ho => hob o.1 (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)),
          fun o ho => hob o.1 (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩)), hpo⟩
      · let gs := (res1.obls.toList.map (·.1) ++ res2.obls.toList.map (·.1)) ++ eqs
        have hmem_all : ∀ g ∈ gs, holds V g := by
          intro g hg
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
          have hk' : k < sgs.toArray.size := by simpa [gs, hlen9] using hk
          have hsg := hslices k hk'
          rw [getElem!_pos sgs.toArray k hk'] at hsg
          have hiff := v9 V m1e mf hV1 k hk (by simpa using hk')
          exact (hiff.mp (by simpa using hsg)) hpre
        refine ⟨fun o ho => hmem_all o.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩))),
          fun o ho => hmem_all o.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩))),
          fun e he => hmem_all e (List.mem_append_right _ he)⟩
    refine ⟨hall.1, hall.2.1, fun M1 M2 hM1 hM2 p hp hnt1 hnt2 => ?_⟩
    exact veqs V mf (hV1.mono sTail) (hV2.mono sTail) hall.2.2 M1 M2 hM1 hM2 p
      (Array.mem_toList_iff.mpr hp) hnt1 hnt2
  · cases hs

private theorem proveEquiv_sound_of_core {c1 c2 : Ctx} {uncompared : List String} {s : EquivSym}
    (hs : symEquiv c1 c2 uncompared = .ok s)
    (hhdr : proveEquivHeaderOK s = true)
    (hvalid : ∀ V m0 mf, s.dag.Cons V m0 mf →
      holds V s.goal ∨ ∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]!)
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfix1 : c1.Fixed m0_1) (hfix2 : c2.Fixed m0_2)
    (hbuf : EquivBufAgree c1 c2 m0_1 m0_2)
    (hreq : EquivRequires c1 s m0_1)
    (ms1 ms2 : Nat → Loc → UInt8) (h01 : ms1 0 = m0_1) (h02 : ms2 0 = m0_2)
    (hrun1 : ∀ g < c1.groups.size, ∃ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d ∧
      (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms1 (g + 1))
    (hrun2 : ∀ g < c2.groups.size, ∃ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d ∧
      (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms2 (g + 1)) :
    (∀ g < c1.groups.size,
      (∃ fin, RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
        (ms1 g) fin) ∧
      ∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
        (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c1.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms1 (g + 1)) ∧
    (∀ g < c2.groups.size,
      (∃ fin, RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
        (ms2 g) fin) ∧
      ∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
        (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c2.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms2 (g + 1)) ∧
    EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size) := by
  simp only [proveEquivHeaderOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hhdr
  obtain ⟨hwf, hinAll⟩ := hhdr
  have hinGe : ∀ k l, s.dag.inputs.get? k = some l → s.canonBase ≤ l.alloc := by
    intro k l hk
    have hmem : (k, l) ∈ s.dag.inputs.toList := by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]
      exact hk
    exact hinAll (k, l) hmem
  obtain ⟨d1, d2, d3, hlay, hbase, _, hl1, hl2, sd23, sd3, houtEq, hsem⟩ :=
    symEquiv_parts hs hfix1 hfix2 hbuf
  have hlf := equivLayoutOK_facts hlay
  have hinit1 : InitOK (equivInitByte c1 c1 s.canonBase) c1.isTg
      (equivExtMem c1 s.canonBase m0_1 m0_1) := by
    rw [hbase]; exact equivInitByte_ok1 hlf hfix1
  have hinit2 : InitOK (equivInitByte c1 c2 s.canonBase) c2.isTg
      (equivExtMem c1 s.canonBase m0_1 m0_2) := by
    rw [hbase]; exact equivInitByte_ok2 hlf hfix2 hbuf
  obtain ⟨s1, hrunL1⟩ := launchWith_runs_fp M hl1 hinit1
  obtain ⟨s2, hrunL2⟩ := launchWith_runs_fp M hl2 hinit2
  have hsubSpec : s.specDag.Sub s.dag := s1.trans (s2.trans (sd23.trans sd3))
  have hsubD1 : d1.Sub s.dag := s2.trans (sd23.trans sd3)
  have hsubD2 : d2.Sub s.dag := sd23.trans sd3
  let m1e := equivExtMem c1 s.canonBase m0_1 m0_1
  let m2e := equivExtMem c1 s.canonBase m0_1 m0_2
  let V := s.dag.evalV m1e (fun _ => 0)
  have hV1 : s.dag.Cons V m1e (fun _ => 0) := evalV_cons hwf
  have hV2 : s.dag.Cons V m2e (fun _ => 0) := dag_cons_equivExtMem hinGe hV1
  have hreqV : ∀ x ∈ s.reqs.toList, holds V x := by
    intro x hx
    have hx' : x ∈ s.reqs := by simpa using hx
    have := hreq x hx'
    cases x with
    | imm v => exact this
    | node j =>
      by_cases hj : j < s.specDag.nodes.size
      · have heq : V j = s.specDag.evalV m1e (fun _ => 0) j := evalV_sub hsubSpec hwf hj
        simp only [holds, Arg.val] at this ⊢
        rw [heq]; exact this
      · rw [holds, Arg.val, evalV_past (Nat.le_of_not_lt hj)] at this
        simp [BitVec.ofNat] at this
  obtain ⟨hob1, hob2, heqOut⟩ := hsem V (fun _ => 0) hV1 hV2 (hvalid V m1e (fun _ => 0) hV1) hreqV
  obtain ⟨ms1', _, _, h01', hM1, hgr1⟩ :=
    hrunL1 V (fun _ => 0) (hV1.mono hsubD1) (fun o ho => hob1 o (by simpa using ho))
  obtain ⟨ms2', _, _, h02', hM2, hgr2⟩ :=
    hrunL2 V (fun _ => 0) (hV2.mono hsubD2) (fun o ho => hob2 o (by simpa using ho))
  let P : Loc → Prop := fun a => a.alloc < s.canonBase
  have hBP1 : ∀ a, InB { sizes := c1.sizes, cap := c1.cap } a → P a := by
    rintro a ⟨S, hS, _⟩
    dsimp only [P]
    rw [hbase]
    exact hlf.sizes1 a.space a.alloc S hS
  have hBP2 : ∀ a, InB { sizes := c2.sizes, cap := c2.cap } a → P a := by
    rintro a ⟨S, hS, _⟩
    dsimp only [P]
    rw [hbase]
    exact hlf.sizes2 a.space a.alloc S hS
  have hms1 : ∀ g ≤ c1.groups.size,
      (∀ a, P a → ms1 g a = ms1' g a) ∧
      (∀ hg : g < c1.groups.size,
        (∃ fin, RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
          (ms1 g) fin) ∧
        ∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
          (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) →
          (∀ j < groupSize c1.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms1 (g + 1)) := by
    have hstep : ∀ g ≤ c1.groups.size, ∀ a, P a → ms1 g a = ms1' g a := by
      intro g; induction g with
      | zero =>
        intro _ a ha
        rw [h01, h01']
        unfold equivExtMem
        simp [Nat.not_le.mpr ha]
      | succ g ih =>
        intro hg a ha
        obtain ⟨fin, hf2, hsr, hdone⟩ := hgr1 g (by omega)
        obtain ⟨m2', hsr', hm2'⟩ := runFp_pred_frame hsr hBP1 (ih (by omega))
        obtain ⟨d, hd, hh, hd2⟩ := hrun1 g (by omega)
        have hend := group_end hsr'.toRunIn hdone hd hh
        rw [← hd2, hend.2]
        exact (hm2' a ha).trans (congrFun hf2 a)
    intro g hg
    refine ⟨hstep g hg, fun hglt => ?_⟩
    obtain ⟨fin, hf2, hsr, hdone⟩ := hgr1 g hglt
    obtain ⟨m2', hsr', _⟩ := runFp_pred_frame hsr hBP1 (hstep g hg)
    obtain ⟨d0, hd0, hh0, hd02⟩ := hrun1 g hglt
    have hend0 := group_end hsr'.toRunIn hdone hd0 hh0
    refine ⟨⟨(fin.1, m2'), hsr'.toRunIn⟩, fun d hd hh => ?_⟩
    obtain ⟨ha, hb⟩ := group_end hsr'.toRunIn hdone hd hh
    exact ⟨ha, by rw [hb, ← hend0.2, hd02]⟩
  have hms2 : ∀ g ≤ c2.groups.size,
      (∀ a, P a → ms2 g a = ms2' g a) ∧
      (∀ hg : g < c2.groups.size,
        (∃ fin, RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
          (ms2 g) fin) ∧
        ∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
          (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) →
          (∀ j < groupSize c2.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms2 (g + 1)) := by
    have hstep : ∀ g ≤ c2.groups.size, ∀ a, P a → ms2 g a = ms2' g a := by
      intro g; induction g with
      | zero =>
        intro _ a ha
        rw [h02, h02']
        unfold equivExtMem
        simp [Nat.not_le.mpr ha]
      | succ g ih =>
        intro hg a ha
        obtain ⟨fin, hf2, hsr, hdone⟩ := hgr2 g (by omega)
        obtain ⟨m2', hsr', hm2'⟩ := runFp_pred_frame hsr hBP2 (ih (by omega))
        obtain ⟨d, hd, hh, hd2⟩ := hrun2 g (by omega)
        have hend := group_end hsr'.toRunIn hdone hd hh
        rw [← hd2, hend.2]
        exact (hm2' a ha).trans (congrFun hf2 a)
    intro g hg
    refine ⟨hstep g hg, fun hglt => ?_⟩
    obtain ⟨fin, hf2, hsr, hdone⟩ := hgr2 g hglt
    obtain ⟨m2', hsr', _⟩ := runFp_pred_frame hsr hBP2 (hstep g hg)
    obtain ⟨d0, hd0, hh0, hd02⟩ := hrun2 g hglt
    have hend0 := group_end hsr'.toRunIn hdone hd0 hh0
    refine ⟨⟨(fin.1, m2'), hsr'.toRunIn⟩, fun d hd hh => ?_⟩
    obtain ⟨ha, hb⟩ := group_end hsr'.toRunIn hdone hd hh
    exact ⟨ha, by rw [hb, ← hend0.2, hd02]⟩
  refine ⟨fun g hg => (hms1 g (Nat.le_of_lt hg)).2 hg,
          fun g hg => (hms2 g (Nat.le_of_lt hg)).2 hg, ?_⟩
  intro b1 as1 al1 b2 as2 al2 hf1 hf2 hcmp off
  obtain ⟨⟨i1, hi1, hei1⟩, _⟩ := findBufByName_mem hf1
  obtain ⟨⟨i2, hi2, hei2⟩, hnm2⟩ := findBufByName_mem hf2
  obtain ⟨b2', as2', al2', hf2', hasEq, hnt1, hnt2, hlt1, hlt2⟩ := hlf.bufMatch i1 hi1 b1 as1 al1 hei1
  have heq2 : (b2', as2', al2') = (b2, as2, al2) := Option.some.inj (hf2'.symm.trans hf2)
  rcases heq2 with ⟨rfl, rfl, rfl⟩
  let l1 : Loc := { space := as1, alloc := al1, off }
  let l2 : Loc := { space := as2, alloc := al2, off }
  have hp1_lt : P l1 := by dsimp only [P, l1]; rw [hbase]; unfold equivCanonBase; omega
  have hp2_lt : P l2 := by dsimp only [P, l2]; rw [hbase]; unfold equivCanonBase; omega
  rw [(hms1 c1.groups.size (Nat.le_refl _)).1 l1 hp1_lt,
      (hms2 c2.groups.size (Nat.le_refl _)).1 l2 hp2_lt]
  have hntg1 : c1.isTg l1 = false := hnt1
  have hntg2 : c2.isTg l2 = false := hnt2
  have hfa1 : findBufByAlloc c1 al1 = some (b1, as1, al1) := by
    have := findBufByAlloc_of_idx hlf.dist1a hi1
    rwa [hei1] at this
  have hfa2 : findBufByAlloc c2 al2 = some (b2, as2, al2) := by
    have := findBufByAlloc_of_idx hlf.dist2a hi2
    rwa [hei2] at this
  have hnt1' : ¬ al1 ∈ c1.setup.tgAllocs := by simpa using hnt1
  have hnt2' : ¬ al2 ∈ c2.setup.tgAllocs := by simpa using hnt2
  have hcp1 : comparedPairOf1 c1 c2 uncompared l1 = some (l1, l2) := by
    unfold comparedPairOf1
    dsimp only [bind, Option.bind, l1, l2]
    simp [Ctx.isTg, hfa1, hcmp, hf2, hnt1', hnt2', hasEq]
  have hcp2 : comparedPairOf2 c1 c2 uncompared l2 = some (l1, l2) := by
    unfold comparedPairOf2
    have hcmp2 : comparedBuf uncompared b2 = true := by
      unfold comparedBuf at hcmp ⊢; rwa [hnm2]
    have hf1' : findBufByName c1 b2.name = some (b1, as1, al1) := by rwa [hnm2]
    dsimp only [bind, Option.bind, l1, l2]
    simp [Ctx.isTg, hfa2, hcmp2, hf1', hnt1', hnt2', hasEq]
  by_cases hwr : s.res1.mem.get? l1 ≠ none ∨ s.res2.mem.get? l2 ≠ none
  · exact heqOut (ms1' c1.groups.size) (ms2' c2.groups.size) hM1 hM2 (l1, l2)
      (houtEq ▸ equivPairs_mem hcp1 hcp2 hwr) hntg1 hntg2
  · have h1n : s.res1.mem.get? l1 = none := Classical.byContradiction fun h => hwr (.inl h)
    have h2n : s.res2.mem.get? l2 = none := Classical.byContradiction fun h => hwr (.inr h)
    have hm1 := hM1 l1; rw [h1n] at hm1
    have hm2 := hM2 l2; rw [h2n] at hm2
    rw [hm1 hntg1, hm2 hntg2]
    have he1 : equivExtMem c1 s.canonBase m0_1 m0_1 l1 = m0_1 l1 := by
      unfold equivExtMem; simp [Nat.not_le.mpr hp1_lt]
    have he2 : equivExtMem c1 s.canonBase m0_1 m0_2 l2 = m0_2 l2 := by
      unfold equivExtMem; simp [Nat.not_le.mpr hp2_lt]
    rw [he1, he2]
    subst hasEq
    exact hbuf b1 as1 al1 b2 as1 al2 hf1 hf2 as1 off

/-- **Kernel equivalence checking is sound (monolithic LRAT certificate).** -/
theorem proveEquiv_sound {c1 c2 : Ctx} {uncompared : List String} {s : EquivSym}
    {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hs : symEquiv c1 c2 uncompared = .ok s) (hok : proveEquivOKSym s proof = true)
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfix1 : c1.Fixed m0_1) (hfix2 : c2.Fixed m0_2)
    (hbuf : EquivBufAgree c1 c2 m0_1 m0_2)
    (hreq : EquivRequires c1 s m0_1)
    (ms1 ms2 : Nat → Loc → UInt8) (h01 : ms1 0 = m0_1) (h02 : ms2 0 = m0_2)
    (hrun1 : ∀ g < c1.groups.size, ∃ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d ∧
      (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms1 (g + 1))
    (hrun2 : ∀ g < c2.groups.size, ∃ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d ∧
      (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms2 (g + 1)) :
    (∀ g < c1.groups.size,
      (∃ fin, RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
        (ms1 g) fin) ∧
      ∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
        (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c1.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms1 (g + 1)) ∧
    (∀ g < c2.groups.size,
      (∃ fin, RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
        (ms2 g) fin) ∧
      ∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
        (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c2.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms2 (g + 1)) ∧
    EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size) := by
  simp only [proveEquivOKSym, Bool.and_eq_true] at hok
  have hwf : s.dag.wfB = true := (Bool.and_eq_true _ _ |>.mp hok.1).1
  exact proveEquiv_sound_of_core hs hok.1
    (fun V m0 mf hV => .inl (checkGoalArg_holds hwf hok.2 hV))
    M m0_1 m0_2 hfix1 hfix2 hbuf hreq ms1 ms2 h01 h02 hrun1 hrun2

/-- **Kernel equivalence checking is sound (sliced per-goal LRAT certificates).** -/
theorem proveEquiv_sound_sliced {c1 c2 : Ctx} {uncompared : List String} {s : EquivSym}
    {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hs : symEquiv c1 c2 uncompared = .ok s) (hok : proveEquivOKSliced s proofs = true)
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfix1 : c1.Fixed m0_1) (hfix2 : c2.Fixed m0_2)
    (hbuf : EquivBufAgree c1 c2 m0_1 m0_2)
    (hreq : EquivRequires c1 s m0_1)
    (ms1 ms2 : Nat → Loc → UInt8) (h01 : ms1 0 = m0_1) (h02 : ms2 0 = m0_2)
    (hrun1 : ∀ g < c1.groups.size, ∃ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d ∧
      (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms1 (g + 1))
    (hrun2 : ∀ g < c2.groups.size, ∃ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d ∧
      (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms2 (g + 1)) :
    (∀ g < c1.groups.size,
      (∃ fin, RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
        (ms1 g) fin) ∧
      ∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
        (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c1.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms1 (g + 1)) ∧
    (∀ g < c2.groups.size,
      (∃ fin, RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
        (ms2 g) fin) ∧
      ∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
        (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c2.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms2 (g + 1)) ∧
    EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size) := by
  simp only [proveEquivOKSliced, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨hhdr, hsz⟩, hall⟩ := hok
  have hwf : s.dag.wfB = true := (Bool.and_eq_true _ _ |>.mp hhdr).1
  exact proveEquiv_sound_of_core hs hhdr
    (fun V m0 mf hV => .inr fun k hk => by
      have hck := hall k (List.mem_range.mpr hk)
      exact checkGoalArg_holds hwf hck hV)
    M m0_1 m0_2 hfix1 hfix2 hbuf hreq ms1 ms2 h01 h02 hrun1 hrun2

private theorem proveEquiv_sound_terminates_core {c1 c2 : Ctx} {uncompared : List String}
    {s : EquivSym} (hs : symEquiv c1 c2 uncompared = .ok s)
    (hhdr : proveEquivHeaderOK s = true)
    (hvalid : ∀ V m0 mf, s.dag.Cons V m0 mf →
      holds V s.goal ∨ ∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]!)
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfix1 : c1.Fixed m0_1) (hfix2 : c2.Fixed m0_2)
    (hbuf : EquivBufAgree c1 c2 m0_1 m0_2)
    (hreq : EquivRequires c1 s m0_1) :
    ∃ ms1 ms2 : Nat → Loc → UInt8,
      ms1 0 = m0_1 ∧ ms2 0 = m0_2 ∧
      (∀ g < c1.groups.size,
        ∃ fin, fin.2 = ms1 (g + 1) ∧
          RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
            (ms1 g) fin ∧
          Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) fin ∧
          (∀ j < groupSize c1.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
          (0 < groupSize c1.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c1.kernelOf M g)) k (c1.start M g, ms1 g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
                ∃ m ≤ B, StarN (PStep (c1.kernelOf M g)) m d fin))) ∧
      (∀ g < c2.groups.size,
        ∃ fin, fin.2 = ms2 (g + 1) ∧
          RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
            (ms2 g) fin ∧
          Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) fin ∧
          (∀ j < groupSize c2.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
          (0 < groupSize c2.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c2.kernelOf M g)) k (c2.start M g, ms2 g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
                ∃ m ≤ B, StarN (PStep (c2.kernelOf M g)) m d fin))) ∧
      EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size) := by
  have hhdr' := hhdr
  simp only [proveEquivHeaderOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hhdr'
  obtain ⟨hwf, hinAll⟩ := hhdr'
  have hinGe : ∀ k l, s.dag.inputs.get? k = some l → s.canonBase ≤ l.alloc := by
    intro k l hk
    have hmem : (k, l) ∈ s.dag.inputs.toList := by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]
      exact hk
    exact hinAll (k, l) hmem
  obtain ⟨d1, d2, d3, hlay, hbase, _, hl1, hl2, sd23, sd3, _, hsem⟩ :=
    symEquiv_parts hs hfix1 hfix2 hbuf
  have hlf := equivLayoutOK_facts hlay
  have hinit1 : InitOK (equivInitByte c1 c1 s.canonBase) c1.isTg
      (equivExtMem c1 s.canonBase m0_1 m0_1) := by
    rw [hbase]; exact equivInitByte_ok1 hlf hfix1
  have hinit2 : InitOK (equivInitByte c1 c2 s.canonBase) c2.isTg
      (equivExtMem c1 s.canonBase m0_1 m0_2) := by
    rw [hbase]; exact equivInitByte_ok2 hlf hfix2 hbuf
  obtain ⟨s1, hrunL1⟩ := launchWith_runs_fp M hl1 hinit1
  obtain ⟨s2, hrunL2⟩ := launchWith_runs_fp M hl2 hinit2
  have hsubSpec : s.specDag.Sub s.dag := s1.trans (s2.trans (sd23.trans sd3))
  have hsubD1 : d1.Sub s.dag := s2.trans (sd23.trans sd3)
  have hsubD2 : d2.Sub s.dag := sd23.trans sd3
  let m1e := equivExtMem c1 s.canonBase m0_1 m0_1
  let m2e := equivExtMem c1 s.canonBase m0_1 m0_2
  let V := s.dag.evalV m1e (fun _ => 0)
  have hV1 : s.dag.Cons V m1e (fun _ => 0) := evalV_cons hwf
  have hV2 : s.dag.Cons V m2e (fun _ => 0) := dag_cons_equivExtMem hinGe hV1
  have hreqV : ∀ x ∈ s.reqs.toList, holds V x := by
    intro x hx
    have hx' : x ∈ s.reqs := by simpa using hx
    have := hreq x hx'
    cases x with
    | imm v => exact this
    | node j =>
      by_cases hj : j < s.specDag.nodes.size
      · have heq : V j = s.specDag.evalV m1e (fun _ => 0) j := evalV_sub hsubSpec hwf hj
        simp only [holds, Arg.val] at this ⊢
        rw [heq]; exact this
      · rw [holds, Arg.val, evalV_past (Nat.le_of_not_lt hj)] at this
        simp [BitVec.ofNat] at this
  obtain ⟨hob1, hob2, _⟩ := hsem V (fun _ => 0) hV1 hV2 (hvalid V m1e (fun _ => 0) hV1) hreqV
  obtain ⟨ms1', _, _, h01', _, hgr1⟩ :=
    hrunL1 V (fun _ => 0) (hV1.mono hsubD1) (fun o ho => hob1 o (by simpa using ho))
  obtain ⟨ms2', _, _, h02', _, hgr2⟩ :=
    hrunL2 V (fun _ => 0) (hV2.mono hsubD2) (fun o ho => hob2 o (by simpa using ho))
  let P : Loc → Prop := fun a => a.alloc < s.canonBase
  have hBP1 : ∀ a, InB { sizes := c1.sizes, cap := c1.cap } a → P a := by
    rintro a ⟨S, hS, _⟩
    dsimp only [P]
    rw [hbase]
    exact hlf.sizes1 a.space a.alloc S hS
  have hBP2 : ∀ a, InB { sizes := c2.sizes, cap := c2.cap } a → P a := by
    rintro a ⟨S, hS, _⟩
    dsimp only [P]
    rw [hbase]
    exact hlf.sizes2 a.space a.alloc S hS
  let ms1 : Nat → Loc → UInt8 := fun g a => if a.alloc < s.canonBase then ms1' g a else m0_1 a
  let ms2 : Nat → Loc → UInt8 := fun g a => if a.alloc < s.canonBase then ms2' g a else m0_2 a
  have h01 : ms1 0 = m0_1 := by
    funext a
    dsimp only [ms1]
    split
    · rename_i hlt
      rw [h01']
      unfold equivExtMem
      simp [Nat.not_le.mpr hlt]
    · rfl
  have h02 : ms2 0 = m0_2 := by
    funext a
    dsimp only [ms2]
    split
    · rename_i hlt
      rw [h02']
      unfold equivExtMem
      simp [Nat.not_le.mpr hlt]
    · rfl
  have hterm1 : ∀ g < c1.groups.size,
      ∃ fin, fin.2 = ms1 (g + 1) ∧
        RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
          (ms1 g) fin ∧
        Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) fin ∧
        (∀ j < groupSize c1.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
        (0 < groupSize c1.groups[g]! →
          ∃ B : Nat,
            (∀ k d, StarN (PStep (c1.kernelOf M g)) k (c1.start M g, ms1 g) d → k ≤ B) ∧
            (∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
              ∃ m ≤ B, StarN (PStep (c1.kernelOf M g)) m d fin)) := by
    intro g hg
    obtain ⟨fin, hf2, hsr, hdone⟩ := hgr1 g hg
    obtain ⟨m2', hsr', hm2P, hm2NP⟩ :=
      runFp_pred_frame_exact (m2 := ms1 g) hsr hBP1 (fun a ha => by dsimp only [ms1, P] at ha ⊢; simp [ha])
    have hm2eq : m2' = ms1 (g + 1) := by
      funext a
      dsimp only [ms1]
      by_cases ha : a.alloc < s.canonBase
      · simp only [ha, ↓reduceIte]
        exact (hm2P a ha).trans (congrFun hf2 a)
      · simp only [ha, ↓reduceIte]
        have hnp := hm2NP a ha
        dsimp only [ms1] at hnp
        simpa [ha] using hnp
    rw [hm2eq] at hsr'
    refine ⟨(fin.1, ms1 (g + 1)), rfl, hsr'.toRunIn, run_to_pstep hsr'.run, hdone, fun hpos => ?_⟩
    have hne : (c1.kernelOf M g).ids ≠ [] := by
      intro he
      have hlen : (c1.kernelOf M g).ids.length = 0 := by rw [he]; rfl
      have hids : (c1.kernelOf M g).ids = List.range (groupSize c1.groups[g]!) := rfl
      rw [hids, List.length_range] at hlen
      omega
    obtain ⟨B, hB, hreach, _⟩ := run_terminates_all (c1.kernelOf M g) hne hsr'.run
    exact ⟨B, hB, hreach⟩
  have hterm2 : ∀ g < c2.groups.size,
      ∃ fin, fin.2 = ms2 (g + 1) ∧
        RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
          (ms2 g) fin ∧
        Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) fin ∧
        (∀ j < groupSize c2.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
        (0 < groupSize c2.groups[g]! →
          ∃ B : Nat,
            (∀ k d, StarN (PStep (c2.kernelOf M g)) k (c2.start M g, ms2 g) d → k ≤ B) ∧
            (∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
              ∃ m ≤ B, StarN (PStep (c2.kernelOf M g)) m d fin)) := by
    intro g hg
    obtain ⟨fin, hf2, hsr, hdone⟩ := hgr2 g hg
    obtain ⟨m2', hsr', hm2P, hm2NP⟩ :=
      runFp_pred_frame_exact (m2 := ms2 g) hsr hBP2 (fun a ha => by dsimp only [ms2, P] at ha ⊢; simp [ha])
    have hm2eq : m2' = ms2 (g + 1) := by
      funext a
      dsimp only [ms2]
      by_cases ha : a.alloc < s.canonBase
      · simp only [ha, ↓reduceIte]
        exact (hm2P a ha).trans (congrFun hf2 a)
      · simp only [ha, ↓reduceIte]
        have hnp := hm2NP a ha
        dsimp only [ms2] at hnp
        simpa [ha] using hnp
    rw [hm2eq] at hsr'
    refine ⟨(fin.1, ms2 (g + 1)), rfl, hsr'.toRunIn, run_to_pstep hsr'.run, hdone, fun hpos => ?_⟩
    have hne : (c2.kernelOf M g).ids ≠ [] := by
      intro he
      have hlen : (c2.kernelOf M g).ids.length = 0 := by rw [he]; rfl
      have hids : (c2.kernelOf M g).ids = List.range (groupSize c2.groups[g]!) := rfl
      rw [hids, List.length_range] at hlen
      omega
    obtain ⟨B, hB, hreach, _⟩ := run_terminates_all (c2.kernelOf M g) hne hsr'.run
    exact ⟨B, hB, hreach⟩
  have hrun1 : ∀ g < c1.groups.size,
      ∃ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d ∧
        (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms1 (g + 1) := by
    intro g hg
    obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := hterm1 g hg
    refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
    obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
    rw [hth]; rfl
  have hrun2 : ∀ g < c2.groups.size,
      ∃ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d ∧
        (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms2 (g + 1) := by
    intro g hg
    obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := hterm2 g hg
    refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
    obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
    rw [hth]; rfl
  have heq := (proveEquiv_sound_of_core hs hhdr hvalid M m0_1 m0_2 hfix1 hfix2 hbuf hreq
    ms1 ms2 h01 h02 hrun1 hrun2).2.2
  exact ⟨ms1, ms2, h01, h02, hterm1, hterm2, heq⟩

/-- **Total kernel equivalence soundness (monolithic LRAT certificate, discharging `hrun1`/`hrun2`).**
For every valid pair of initial memories `m0_1`, `m0_2`, terminating sequential executions `ms1`,
`ms2` exist unconditionally, every threadgroup terminates cleanly with all threads at `.done` (and
every schedule of any non-empty threadgroup is step-bounded and deadlock-free via
`run_terminates_all`), and final memories agree bit-for-bit on every compared spec
buffer. -/
theorem proveEquiv_sound_terminates {c1 c2 : Ctx} {uncompared : List String} {s : EquivSym}
    {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hs : symEquiv c1 c2 uncompared = .ok s) (hok : proveEquivOKSym s proof = true)
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfix1 : c1.Fixed m0_1) (hfix2 : c2.Fixed m0_2)
    (hbuf : EquivBufAgree c1 c2 m0_1 m0_2)
    (hreq : EquivRequires c1 s m0_1) :
    ∃ ms1 ms2 : Nat → Loc → UInt8,
      ms1 0 = m0_1 ∧ ms2 0 = m0_2 ∧
      (∀ g < c1.groups.size,
        ∃ fin, fin.2 = ms1 (g + 1) ∧
          RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
            (ms1 g) fin ∧
          Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) fin ∧
          (∀ j < groupSize c1.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
          (0 < groupSize c1.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c1.kernelOf M g)) k (c1.start M g, ms1 g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
                ∃ m ≤ B, StarN (PStep (c1.kernelOf M g)) m d fin))) ∧
      (∀ g < c2.groups.size,
        ∃ fin, fin.2 = ms2 (g + 1) ∧
          RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
            (ms2 g) fin ∧
          Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) fin ∧
          (∀ j < groupSize c2.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
          (0 < groupSize c2.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c2.kernelOf M g)) k (c2.start M g, ms2 g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
                ∃ m ≤ B, StarN (PStep (c2.kernelOf M g)) m d fin))) ∧
      EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size) := by
  simp only [proveEquivOKSym, Bool.and_eq_true] at hok
  have hwf : s.dag.wfB = true := (Bool.and_eq_true _ _ |>.mp hok.1).1
  exact proveEquiv_sound_terminates_core hs hok.1
    (fun V m0 mf hV => .inl (checkGoalArg_holds hwf hok.2 hV))
    M m0_1 m0_2 hfix1 hfix2 hbuf hreq

/-- **Total kernel equivalence soundness (sliced LRAT certificates, discharging `hrun1`/`hrun2`).** -/
theorem proveEquiv_sound_sliced_terminates {c1 c2 : Ctx} {uncompared : List String} {s : EquivSym}
    {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hs : symEquiv c1 c2 uncompared = .ok s) (hok : proveEquivOKSliced s proofs = true)
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfix1 : c1.Fixed m0_1) (hfix2 : c2.Fixed m0_2)
    (hbuf : EquivBufAgree c1 c2 m0_1 m0_2)
    (hreq : EquivRequires c1 s m0_1) :
    ∃ ms1 ms2 : Nat → Loc → UInt8,
      ms1 0 = m0_1 ∧ ms2 0 = m0_2 ∧
      (∀ g < c1.groups.size,
        ∃ fin, fin.2 = ms1 (g + 1) ∧
          RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
            (ms1 g) fin ∧
          Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) fin ∧
          (∀ j < groupSize c1.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
          (0 < groupSize c1.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c1.kernelOf M g)) k (c1.start M g, ms1 g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
                ∃ m ≤ B, StarN (PStep (c1.kernelOf M g)) m d fin))) ∧
      (∀ g < c2.groups.size,
        ∃ fin, fin.2 = ms2 (g + 1) ∧
          RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
            (ms2 g) fin ∧
          Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) fin ∧
          (∀ j < groupSize c2.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
          (0 < groupSize c2.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c2.kernelOf M g)) k (c2.start M g, ms2 g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
                ∃ m ≤ B, StarN (PStep (c2.kernelOf M g)) m d fin))) ∧
      EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size) := by
  simp only [proveEquivOKSliced, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨hhdr, hsz⟩, hall⟩ := hok
  have hwf : s.dag.wfB = true := (Bool.and_eq_true _ _ |>.mp hhdr).1
  exact proveEquiv_sound_terminates_core hs hhdr
    (fun V m0 mf hV => .inr fun k hk => by
      have hck := hall k (List.mem_range.mpr hk)
      exact checkGoalArg_holds hwf hck hV)
    M m0_1 m0_2 hfix1 hfix2 hbuf hreq

/-! ## Compositional Kernel Equivalence via `RelSim`, `RegionRefines` & `LoopSummary` -/

/-- Concrete multi-threadgroup launch state: `(nextGroupIdx, globalMem)`. -/
abbrev LaunchState := Nat × (Loc → UInt8)

/-- Active domain of a launch `c`: threadgroup index `g < c.groups.size`. -/
def LaunchIn (c : Ctx) (st : LaunchState) : Prop :=
  st.1 < c.groups.size

/-- One concrete AIR threadgroup transition of launch `c`: execute threadgroup `st.1` to a
halting `PStep` configuration and advance to `(st.1 + 1, d.2)`. -/
def LaunchStep (M : Type) [Inhabited M] (c : Ctx) (st st' : LaunchState) : Prop :=
  st.1 < c.groups.size ∧ st'.1 = st.1 + 1 ∧
    ∃ d, Star (PStep (c.kernelOf M st.1)) (c.start M st.1, st.2) d ∧
      (∀ j ∈ (c.kernelOf M st.1).ids, (c.kernelOf M st.1).step (d.1 j) = .halt) ∧
      d.2 = st'.2

private theorem launchRun_of_seq_aux (M : Type) [Inhabited M] (c : Ctx)
    (ms : Nat → Loc → UInt8)
    (hrun : ∀ g < c.groups.size, ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms (g + 1)) :
    ∀ k g, g + k = c.groups.size →
      RelSim.Run (LaunchStep M c) (LaunchIn c) (g, ms g) (c.groups.size, ms c.groups.size)
  | 0, g, hg => by
    have hge : g = c.groups.size := by omega
    subst hge
    exact .done (by simp [LaunchIn])
  | k + 1, g, hg => by
    have hlt : g < c.groups.size := by omega
    have hstep : LaunchStep M c (g, ms g) (g + 1, ms (g + 1)) := ⟨hlt, rfl, hrun g hlt⟩
    exact .step hlt hstep (launchRun_of_seq_aux M c ms hrun k (g + 1) (by omega))

/-- Every sequential multi-threadgroup halting trace `ms` induces a finished `RelSim.Run` of
`LaunchStep M c`. -/
theorem launchRun_of_seq (M : Type) [Inhabited M] (c : Ctx) (m0 : Loc → UInt8)
    (ms : Nat → Loc → UInt8) (h0 : ms 0 = m0)
    (hrun : ∀ g < c.groups.size, ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms (g + 1)) :
    RelSim.Run (LaunchStep M c) (LaunchIn c) (0, m0) (c.groups.size, ms c.groups.size) := by
  rw [← h0]
  exact launchRun_of_seq_aux M c ms hrun c.groups.size 0 (Nat.zero_add _)

private theorem launchRun_to_seq_aux (M : Type) [Inhabited M] (c : Ctx)
    {st fin : LaunchState} (h : RelSim.Run (LaunchStep M c) (LaunchIn c) st fin) :
    st.1 ≤ c.groups.size →
    fin.1 = c.groups.size ∧
    ∃ ms : Nat → Loc → UInt8, ms st.1 = st.2 ∧ ms c.groups.size = fin.2 ∧
      ∀ g, st.1 ≤ g → g < c.groups.size →
        ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
          (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧
          d.2 = ms (g + 1) := by
  induction h with
  | @done s hout =>
    intro hle
    rcases s with ⟨g, m⟩
    have hge : g = c.groups.size := by
      unfold LaunchIn at hout
      dsimp only at hout
      omega
    refine ⟨hge, fun _ => m, rfl, rfl, fun k hk1 hk2 => by omega⟩
  | @step s s1 fin hin hst _ ih =>
    intro _
    rcases s with ⟨g, m⟩
    rcases hst with ⟨hlt, hg1, d, hstar, hhalt, hd2⟩
    dsimp only at hlt hg1 hstar hhalt hd2
    have hst1 : s1.1 ≤ c.groups.size := by omega
    obtain ⟨hfin1, ms', hms'0, hms'end, hms'run⟩ := ih hst1
    let ms : Nat → Loc → UInt8 := fun k => if k = g then m else ms' k
    refine ⟨hfin1, ms, by simp [ms], ?_, ?_⟩
    · have hne : c.groups.size ≠ g := by omega
      simp [ms, hne, hms'end]
    · intro k hk1 hk2
      by_cases hkg : k = g
      · subst hkg
        have hne : k + 1 ≠ k := by omega
        refine ⟨d, by simpa [ms] using hstar, hhalt, ?_⟩
        simp only [ms, hne, ↓reduceIte]
        rw [← hg1]
        exact hd2.trans hms'0.symm
      · have hne1 : k + 1 ≠ g := by omega
        have hres := hms'run k (by omega) hk2
        simpa [ms, hkg, hne1] using hres

/-- Conversely, every finished `RelSim.Run` of `LaunchStep M c` from `(0, m0)` unpacks to a
concrete sequential threadgroup trace `ms : Nat → Loc → UInt8`. -/
theorem launchRun_to_seq (M : Type) [Inhabited M] (c : Ctx) (m0 : Loc → UInt8)
    {fin : LaunchState} (h : RelSim.Run (LaunchStep M c) (LaunchIn c) (0, m0) fin) :
    fin.1 = c.groups.size ∧
    ∃ ms : Nat → Loc → UInt8, ms 0 = m0 ∧ ms c.groups.size = fin.2 ∧
      ∀ g < c.groups.size,
        ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
          (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧
          d.2 = ms (g + 1) := by
  obtain ⟨hfin, ms, h0, hend, hrun⟩ := launchRun_to_seq_aux M c h (Nat.zero_le _)
  exact ⟨hfin, ms, h0, hend, fun g hg => hrun g (Nat.zero_le _) hg⟩

private theorem launchExec_of_unique_seq (M : Type) [Inhabited M] (c : Ctx)
    (ms : Nat → Loc → UInt8)
    (hstep : ∀ g < c.groups.size,
      LaunchStep M c (g, ms g) (g + 1, ms (g + 1)) ∧
      ∀ st', LaunchStep M c (g, ms g) st' → st' = (g + 1, ms (g + 1))) :
    ∀ k g, g + k = c.groups.size →
      RelSim.Exec (LaunchStep M c) (LaunchIn c) (fun _ => True) (g, ms g)
  | 0, g, hg => by
    have hge : g = c.groups.size := by omega
    subst hge
    exact .done ⟨by simp [LaunchIn], trivial⟩
  | k + 1, g, hg => by
    have hlt : g < c.groups.size := by omega
    obtain ⟨hex, huniq⟩ := hstep g hlt
    exact .step hlt ⟨(g + 1, ms (g + 1)), hex⟩ fun st' hst' => by
      rw [huniq st' hst']
      exact launchExec_of_unique_seq M c ms hstep k (g + 1) (by omega)

/-- Concrete `RelSim.RegionContract` for an LRAT-certified kernel launch equivalence pair. -/
def equivLaunchContract (c1 c2 : Ctx) (uncompared : List String) (s : EquivSym) :
    RelSim.RegionContract LaunchState where
  Rin st1 st2 :=
    st1.1 = 0 ∧ st2.1 = 0 ∧
    c1.Fixed st1.2 ∧ c2.Fixed st2.2 ∧
    EquivBufAgree c1 c2 st1.2 st2.2 ∧
    EquivRequires c1 s st1.2
  Rout _ _ fin1 fin2 :=
    fin1.1 = c1.groups.size ∧ fin2.1 = c2.groups.size ∧
    EquivComparedEq c1 c2 uncompared fin1.2 fin2.2

private theorem proveEquiv_sound_regionRefines_core {c1 c2 : Ctx} {uncompared : List String}
    {s : EquivSym} (hs : symEquiv c1 c2 uncompared = .ok s)
    (hhdr : proveEquivHeaderOK s = true)
    (hvalid : ∀ V m0 mf, s.dag.Cons V m0 mf →
      holds V s.goal ∨ ∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]!)
    (M : Type) [Inhabited M] :
    RelSim.RegionRefines (LaunchStep M c1) (LaunchStep M c2) (LaunchIn c1) (LaunchIn c2)
      (equivLaunchContract c1 c2 uncompared s) := by
  rintro ⟨g1, m0_1⟩ ⟨g2, m0_2⟩ ⟨hg1, hg2, hfix1, hfix2, hbuf, hreq⟩
  dsimp only at hg1 hg2 hfix1 hfix2 hbuf hreq
  subst hg1; subst hg2
  constructor
  · intro _ fin1 fin2 _ hrunL hrunR
    obtain ⟨hf1, ms1, h01, hend1, hseq1⟩ := launchRun_to_seq M c1 m0_1 hrunL
    obtain ⟨hf2, ms2, h02, hend2, hseq2⟩ := launchRun_to_seq M c2 m0_2 hrunR
    have heq := (proveEquiv_sound_of_core hs hhdr hvalid M m0_1 m0_2
      hfix1 hfix2 hbuf hreq ms1 ms2 h01 h02 hseq1 hseq2).2.2
    rw [hend1, hend2] at heq
    exact ⟨hf1, hf2, heq⟩
  · intro _
    obtain ⟨ms1, ms2, h01, h02, hterm1, hterm2, _⟩ :=
      proveEquiv_sound_terminates_core hs hhdr hvalid M m0_1 m0_2 hfix1 hfix2 hbuf hreq
    have hseq1 : ∀ g < c1.groups.size,
        ∃ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d ∧
          (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) ∧
          d.2 = ms1 (g + 1) := by
      intro g hg
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := hterm1 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl
    have hseq2 : ∀ g < c2.groups.size,
        ∃ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d ∧
          (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) ∧
          d.2 = ms2 (g + 1) := by
      intro g hg
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := hterm2 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl
    have hdet2 := (proveEquiv_sound_of_core hs hhdr hvalid M m0_1 m0_2
      hfix1 hfix2 hbuf hreq ms1 ms2 h01 h02 hseq1 hseq2).2.1
    have huniq2 : ∀ g < c2.groups.size,
        LaunchStep M c2 (g, ms2 g) (g + 1, ms2 (g + 1)) ∧
        ∀ st', LaunchStep M c2 (g, ms2 g) st' → st' = (g + 1, ms2 (g + 1)) := by
      intro g hg
      refine ⟨⟨hg, rfl, hseq2 g hg⟩, ?_⟩
      rintro ⟨g', m'⟩ ⟨_, hg', d, hstar, hhalt, hd2⟩
      dsimp only at hg' hd2
      have hm' := ((hdet2 g hg).2 d hstar hhalt).2
      subst hg'
      rw [← hd2, hm']
    rw [← h02]
    exact launchExec_of_unique_seq M c2 ms2 huniq2 c2.groups.size 0 (Nat.zero_add _)

/-- **LRAT kernel equivalence lifts to `RelSim.RegionRefines` (monolithic certificate)**:
any monolithic `proveEquivOKSym` proof is a certified `RegionRefines` contract over the concrete
AIR `LaunchStep` semantics (both `PartialEquiv` and unconditional `TermPres`). -/
theorem proveEquiv_sound_regionRefines {c1 c2 : Ctx} {uncompared : List String} {s : EquivSym}
    {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hs : symEquiv c1 c2 uncompared = .ok s) (hok : proveEquivOKSym s proof = true)
    (M : Type) [Inhabited M] :
    RelSim.RegionRefines (LaunchStep M c1) (LaunchStep M c2) (LaunchIn c1) (LaunchIn c2)
      (equivLaunchContract c1 c2 uncompared s) := by
  simp only [proveEquivOKSym, Bool.and_eq_true] at hok
  have hwf : s.dag.wfB = true := (Bool.and_eq_true _ _ |>.mp hok.1).1
  exact proveEquiv_sound_regionRefines_core hs hok.1
    (fun V m0 mf hV => .inl (checkGoalArg_holds hwf hok.2 hV)) M

/-- **LRAT kernel equivalence lifts to `RelSim.RegionRefines` (sliced certificates)**:
any sliced `proveEquivOKSliced` proof is a certified `RegionRefines` contract over `LaunchStep`. -/
theorem proveEquiv_sound_sliced_regionRefines {c1 c2 : Ctx} {uncompared : List String}
    {s : EquivSym} {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hs : symEquiv c1 c2 uncompared = .ok s) (hok : proveEquivOKSliced s proofs = true)
    (M : Type) [Inhabited M] :
    RelSim.RegionRefines (LaunchStep M c1) (LaunchStep M c2) (LaunchIn c1) (LaunchIn c2)
      (equivLaunchContract c1 c2 uncompared s) := by
  simp only [proveEquivOKSliced, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨hhdr, _⟩, hall⟩ := hok
  have hwf : s.dag.wfB = true := (Bool.and_eq_true _ _ |>.mp hhdr).1
  exact proveEquiv_sound_regionRefines_core hs hhdr
    (fun V m0 mf hV => .inr fun k hk => checkGoalArg_holds hwf (hall k (List.mem_range.mpr hk)) hV)
    M

/-- **General `RegionRefines` → concrete `EquivComparedEq` bridge**:
any two deterministic whole-kernel executions decomposed into `prefix` + certified `RegionRefines`
region + `continuation` satisfy `TotalRefine` and produce bit-for-bit identical compared spec
buffers (`EquivComparedEq c1 c2 uncompared`). -/
theorem equiv_of_regionRefines {σ : Type} {c1 c2 : Ctx} {uncompared : List String}
    {stepL stepR : σ → σ → Prop}
    {wholeL wholeR prefixL prefixR regionL regionR : σ → Prop}
    {contract : RelSim.RegionContract σ}
    (memOf : σ → (Loc → UInt8)) {s t : σ}
    (region : RelSim.RegionRefines stepL stepR regionL regionR contract)
    (prefixInL : ∀ u, prefixL u → wholeL u)
    (prefixInR : ∀ u, prefixR u → wholeR u)
    (regionInL : ∀ u, regionL u → wholeL u)
    (regionInR : ∀ u, regionR u → wholeR u)
    (detL : RelSim.Det stepL wholeL) (detR : RelSim.Det stepR wholeR)
    (original : RelSim.Exec stepL wholeL (fun _ => True) s)
    (matchPrefix : ∀ a, RelSim.Run stepL prefixL s a →
      ∃ b, RelSim.Run stepR prefixR t b ∧ contract.Rin a b)
    (continuation : ∀ a b l r f,
      RelSim.Run stepL prefixL s a → RelSim.Run stepR prefixR t b →
      contract.Rout a b l r → RelSim.Run stepL wholeL l f →
      ∃ g, RelSim.Run stepR wholeR r g ∧
        EquivComparedEq c1 c2 uncompared (memOf f) (memOf g)) :
    RelSim.TotalRefine stepL stepR wholeL wholeR
      (fun f g => EquivComparedEq c1 c2 uncompared (memOf f) (memOf g)) s t ∧
    (∃ f g, RelSim.Run stepL wholeL s f ∧ RelSim.Run stepR wholeR t g ∧
      EquivComparedEq c1 c2 uncompared (memOf f) (memOf g)) := by
  have ht := RelSim.RegionRefines.totalRefineFunction region
    prefixInL prefixInR regionInL regionInR detL detR original matchPrefix continuation
  obtain ⟨g, hg, _⟩ := (ht.2 original).run
  obtain ⟨f, hf, hobs⟩ := ht.1 g hg
  exact ⟨ht, f, g, hf, hg, hobs⟩

/-- **Compositional 3-stage kernel equivalence (`prefix` LRAT + unbounded `LoopSummary` affine
semiring loop + `continuation` LRAT)**:
Composes:
1. A bounded LRAT-certified prefix launch pair `(cPre1, cPre2)` (`proveEquiv_sound_regionRefines`),
2. An arbitrary-length affine recurrence loop over ANY verified `LoopSummary.SemiringLaw ops`,
   comparing flat execution (`runAffineLoop ops chunks.flatten`) against closed-form / chunked
   tile summarization (`summarizeSteps` / `summarizeSteps_chunks`), and
3. A bounded LRAT-certified continuation launch pair `(cPost1, cPost2)`
   (`proveEquiv_sound_regionRefines`),
yielding unconditional termination of both stages and bit-for-bit `EquivComparedEq` on the final
compared spec buffers of `(cPost1, cPost2)`. -/
theorem equiv_of_prefix_loopSummary_continuation
    {α : Type} {ops : LoopSummary.SemiringOps α} (law : LoopSummary.SemiringLaw ops)
    {cPre1 cPre2 cPost1 cPost2 : Ctx}
    {uncomparedPre uncomparedPost : List String}
    {sPre sPost : EquivSym}
    {proofPre proofPost : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hsPre : symEquiv cPre1 cPre2 uncomparedPre = .ok sPre)
    (hokPre : proveEquivOKSym sPre proofPre = true)
    (hsPost : symEquiv cPost1 cPost2 uncomparedPost = .ok sPost)
    (hokPost : proveEquivOKSym sPost proofPost = true)
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfixPre1 : cPre1.Fixed m0_1) (hfixPre2 : cPre2.Fixed m0_2)
    (hbufPre : EquivBufAgree cPre1 cPre2 m0_1 m0_2)
    (hreqPre : EquivRequires cPre1 sPre m0_1)
    (extractAcc1 extractAcc2 : (Loc → UInt8) → α)
    (commitAcc1 commitAcc2 : (Loc → UInt8) → α → (Loc → UInt8))
    (chunks : List (List (α × α)))
    (hExtract : ∀ m1 m2, EquivComparedEq cPre1 cPre2 uncomparedPre m1 m2 →
      extractAcc1 m1 = extractAcc2 m2)
    (hBridge : ∀ m1 m2 a1 a2,
      EquivComparedEq cPre1 cPre2 uncomparedPre m1 m2 →
      a1 = a2 →
      cPost1.Fixed (commitAcc1 m1 a1) ∧
      cPost2.Fixed (commitAcc2 m2 a2) ∧
      EquivBufAgree cPost1 cPost2 (commitAcc1 m1 a1) (commitAcc2 m2 a2) ∧
      EquivRequires cPost1 sPost (commitAcc1 m1 a1)) :
    ∃ mPre1 mPre2 mPost1 mPost2 : Loc → UInt8,
      RelSim.Run (LaunchStep M cPre1) (LaunchIn cPre1) (0, m0_1) (cPre1.groups.size, mPre1) ∧
      RelSim.Run (LaunchStep M cPre2) (LaunchIn cPre2) (0, m0_2) (cPre2.groups.size, mPre2) ∧
      let accL := LoopSummary.runAffineLoop ops chunks.flatten (extractAcc1 mPre1)
      let accR := chunks.foldl
        (fun acc ch => LoopSummary.applySummary ops (LoopSummary.summarizeSteps ops ch) acc)
        (extractAcc2 mPre2)
      accL = accR ∧
      RelSim.Run (LaunchStep M cPost1) (LaunchIn cPost1)
        (0, commitAcc1 mPre1 accL) (cPost1.groups.size, mPost1) ∧
      RelSim.Run (LaunchStep M cPost2) (LaunchIn cPost2)
        (0, commitAcc2 mPre2 accR) (cPost2.groups.size, mPost2) ∧
      EquivComparedEq cPost1 cPost2 uncomparedPost mPost1 mPost2 := by
  -- Stage 1: Prefix bounded LRAT equivalence
  obtain ⟨msPre1, msPre2, h0Pre1, h0Pre2, htPre1, htPre2, hEqPre⟩ :=
    proveEquiv_sound_terminates hsPre hokPre M m0_1 m0_2 hfixPre1 hfixPre2 hbufPre hreqPre
  have hPreRun1 : RelSim.Run (LaunchStep M cPre1) (LaunchIn cPre1)
      (0, m0_1) (cPre1.groups.size, msPre1 cPre1.groups.size) :=
    launchRun_of_seq M cPre1 m0_1 msPre1 h0Pre1 (fun g hg => by
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := htPre1 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl)
  have hPreRun2 : RelSim.Run (LaunchStep M cPre2) (LaunchIn cPre2)
      (0, m0_2) (cPre2.groups.size, msPre2 cPre2.groups.size) :=
    launchRun_of_seq M cPre2 m0_2 msPre2 h0Pre2 (fun g hg => by
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := htPre2 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl)
  -- Stage 2: Unbounded chunked affine loop equivalence via `RelSim.affineLoop_chunks_regionRefines`
  let mPre1 := msPre1 cPre1.groups.size
  let mPre2 := msPre2 cPre2.groups.size
  have hInitEq : extractAcc1 mPre1 = extractAcc2 mPre2 := hExtract mPre1 mPre2 hEqPre
  let x0 := extractAcc1 mPre1
  have hLoopRef := RelSim.affineLoop_chunks_regionRefines law
  have hRunFlat : RelSim.Run (RelSim.tiledAffineStepL ops) RelSim.tiledAffineIn
      (.flat chunks.flatten x0) (.flat [] (LoopSummary.runAffineLoop ops chunks.flatten x0)) :=
    RelSim.tiledAffine_runL ops chunks.flatten x0
  have hRunTiled : RelSim.Run (RelSim.tiledAffineStepR ops) RelSim.tiledAffineIn
      (.tiled chunks x0)
      (.tiled [] (chunks.foldl
        (fun acc ch => LoopSummary.applySummary ops (LoopSummary.summarizeSteps ops ch) acc) x0)) :=
    RelSim.tiledAffine_runR ops chunks x0
  have hAccEq0 : LoopSummary.runAffineLoop ops chunks.flatten x0 =
      chunks.foldl
        (fun acc ch => LoopSummary.applySummary ops (LoopSummary.summarizeSteps ops ch) acc) x0 := by
    have hpe := (hLoopRef (.flat chunks.flatten x0) (.tiled chunks x0) ⟨chunks, x0, rfl, rfl⟩).1
    exact hpe (.flat chunks.flatten x0) _ _ trivial hRunFlat hRunTiled
  have hAccEq : LoopSummary.runAffineLoop ops chunks.flatten (extractAcc1 mPre1) =
      chunks.foldl
        (fun acc ch => LoopSummary.applySummary ops (LoopSummary.summarizeSteps ops ch) acc)
        (extractAcc2 mPre2) := by
    simpa [x0, hInitEq] using hAccEq0
  -- Stage 3: Continuation bounded LRAT equivalence
  let accL := LoopSummary.runAffineLoop ops chunks.flatten (extractAcc1 mPre1)
  let accR := chunks.foldl
    (fun acc ch => LoopSummary.applySummary ops (LoopSummary.summarizeSteps ops ch) acc)
    (extractAcc2 mPre2)
  obtain ⟨hfixPost1, hfixPost2, hbufPost, hreqPost⟩ :=
    hBridge mPre1 mPre2 accL accR hEqPre hAccEq
  obtain ⟨msPost1, msPost2, h0Post1, h0Post2, htPost1, htPost2, hEqPost⟩ :=
    proveEquiv_sound_terminates hsPost hokPost M
      (commitAcc1 mPre1 accL) (commitAcc2 mPre2 accR) hfixPost1 hfixPost2 hbufPost hreqPost
  have hPostRun1 : RelSim.Run (LaunchStep M cPost1) (LaunchIn cPost1)
      (0, commitAcc1 mPre1 accL) (cPost1.groups.size, msPost1 cPost1.groups.size) :=
    launchRun_of_seq M cPost1 (commitAcc1 mPre1 accL) msPost1 h0Post1 (fun g hg => by
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := htPost1 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl)
  have hPostRun2 : RelSim.Run (LaunchStep M cPost2) (LaunchIn cPost2)
      (0, commitAcc2 mPre2 accR) (cPost2.groups.size, msPost2 cPost2.groups.size) :=
    launchRun_of_seq M cPost2 (commitAcc2 mPre2 accR) msPost2 h0Post2 (fun g hg => by
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := htPost2 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl)
  exact ⟨mPre1, mPre2, msPost1 cPost1.groups.size, msPost2 cPost2.groups.size,
    hPreRun1, hPreRun2, hAccEq, hPostRun1, hPostRun2, hEqPost⟩

/-- **Compositional 3-stage kernel equivalence (`prefix` LRAT + unbounded double-buffered ping-pong
tile loop + `continuation` LRAT)**:
Composes a bounded LRAT prefix, an arbitrary-trip-count `n : Nat` double-buffered 2-slot ping-pong
pipeline (`LoopSummary.runPingPong` vs `LoopSummary.runSequential`, bridged via
`RelSim.pingPong_regionRefines` and `LoopSummary.pingPong_parity_equiv`), and a bounded LRAT
continuation into bit-for-bit `EquivComparedEq`. -/
theorem equiv_of_prefix_pingPong_continuation
    {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    {cPre1 cPre2 cPost1 cPost2 : Ctx}
    {uncomparedPre uncomparedPost : List String}
    {sPre sPost : EquivSym}
    {proofPre proofPost : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hsPre : symEquiv cPre1 cPre2 uncomparedPre = .ok sPre)
    (hokPre : proveEquivOKSym sPre proofPre = true)
    (hsPost : symEquiv cPost1 cPost2 uncomparedPost = .ok sPost)
    (hokPost : proveEquivOKSym sPost proofPost = true)
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfixPre1 : cPre1.Fixed m0_1) (hfixPre2 : cPre2.Fixed m0_2)
    (hbufPre : EquivBufAgree cPre1 cPre2 m0_1 m0_2)
    (hreqPre : EquivRequires cPre1 sPre m0_1)
    (extractAcc1 extractAcc2 : (Loc → UInt8) → Acc)
    (commitAcc1 commitAcc2 : (Loc → UInt8) → Acc → (Loc → UInt8))
    (n : Nat)
    (hExtract : ∀ m1 m2, EquivComparedEq cPre1 cPre2 uncomparedPre m1 m2 →
      extractAcc1 m1 = extractAcc2 m2)
    (hBridge : ∀ m1 m2 a1 a2,
      EquivComparedEq cPre1 cPre2 uncomparedPre m1 m2 →
      a1 = a2 →
      cPost1.Fixed (commitAcc1 m1 a1) ∧
      cPost2.Fixed (commitAcc2 m2 a2) ∧
      EquivBufAgree cPost1 cPost2 (commitAcc1 m1 a1) (commitAcc2 m2 a2) ∧
      EquivRequires cPost1 sPost (commitAcc1 m1 a1)) :
    ∃ mPre1 mPre2 mPost1 mPost2 : Loc → UInt8,
      RelSim.Run (LaunchStep M cPre1) (LaunchIn cPre1) (0, m0_1) (cPre1.groups.size, mPre1) ∧
      RelSim.Run (LaunchStep M cPre2) (LaunchIn cPre2) (0, m0_2) (cPre2.groups.size, mPre2) ∧
      let accL := LoopSummary.runSequential loadTile consume (extractAcc1 mPre1) n
      let accR := (LoopSummary.runPingPong loadTile consume (extractAcc2 mPre2) n).acc
      accL = accR ∧
      RelSim.Run (LaunchStep M cPost1) (LaunchIn cPost1)
        (0, commitAcc1 mPre1 accL) (cPost1.groups.size, mPost1) ∧
      RelSim.Run (LaunchStep M cPost2) (LaunchIn cPost2)
        (0, commitAcc2 mPre2 accR) (cPost2.groups.size, mPost2) ∧
      EquivComparedEq cPost1 cPost2 uncomparedPost mPost1 mPost2 := by
  obtain ⟨msPre1, msPre2, h0Pre1, h0Pre2, htPre1, htPre2, hEqPre⟩ :=
    proveEquiv_sound_terminates hsPre hokPre M m0_1 m0_2 hfixPre1 hfixPre2 hbufPre hreqPre
  have hPreRun1 : RelSim.Run (LaunchStep M cPre1) (LaunchIn cPre1)
      (0, m0_1) (cPre1.groups.size, msPre1 cPre1.groups.size) :=
    launchRun_of_seq M cPre1 m0_1 msPre1 h0Pre1 (fun g hg => by
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := htPre1 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl)
  have hPreRun2 : RelSim.Run (LaunchStep M cPre2) (LaunchIn cPre2)
      (0, m0_2) (cPre2.groups.size, msPre2 cPre2.groups.size) :=
    launchRun_of_seq M cPre2 m0_2 msPre2 h0Pre2 (fun g hg => by
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := htPre2 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl)
  let mPre1 := msPre1 cPre1.groups.size
  let mPre2 := msPre2 cPre2.groups.size
  have hInitEq : extractAcc1 mPre1 = extractAcc2 mPre2 := hExtract mPre1 mPre2 hEqPre
  let initSt : LoopSummary.PingPongState T Acc :=
    { slot0 := none, slot1 := none, acc := extractAcc2 mPre2, epoch := 0, readSlot := 0, writeSlot := 1 }
  have hPPRef := RelSim.pingPong_regionRefines loadTile consume
  have hpe := (hPPRef (.seq false n (extractAcc1 mPre1)) (.pp false n initSt)
    ⟨false, n, extractAcc1 mPre1, initSt, rfl, rfl, hInitEq.symm⟩).1
  have hRunSeq : RelSim.Run (RelSim.ppSeqStep loadTile consume) RelSim.ppMachineIn
      (.seq false n (extractAcc1 mPre1))
      (.seq true n (LoopSummary.runSequential loadTile consume (extractAcc1 mPre1) n)) :=
    .step rfl rfl (.done (by simp [RelSim.ppMachineIn]))
  have hRunPP : RelSim.Run (RelSim.ppPipeStep loadTile consume) RelSim.ppMachineIn
      (.pp false n initSt)
      (.pp true n (LoopSummary.runPingPong loadTile consume (extractAcc2 mPre2) n)) :=
    .step rfl rfl (.done (by simp [RelSim.ppMachineIn]))
  have hAccEq : LoopSummary.runSequential loadTile consume (extractAcc1 mPre1) n =
      (LoopSummary.runPingPong loadTile consume (extractAcc2 mPre2) n).acc :=
    hpe (.seq false n (extractAcc1 mPre1)) _ _ trivial hRunSeq hRunPP
  let accL := LoopSummary.runSequential loadTile consume (extractAcc1 mPre1) n
  let accR := (LoopSummary.runPingPong loadTile consume (extractAcc2 mPre2) n).acc
  obtain ⟨hfixPost1, hfixPost2, hbufPost, hreqPost⟩ :=
    hBridge mPre1 mPre2 accL accR hEqPre hAccEq
  obtain ⟨msPost1, msPost2, h0Post1, h0Post2, htPost1, htPost2, hEqPost⟩ :=
    proveEquiv_sound_terminates hsPost hokPost M
      (commitAcc1 mPre1 accL) (commitAcc2 mPre2 accR) hfixPost1 hfixPost2 hbufPost hreqPost
  have hPostRun1 : RelSim.Run (LaunchStep M cPost1) (LaunchIn cPost1)
      (0, commitAcc1 mPre1 accL) (cPost1.groups.size, msPost1 cPost1.groups.size) :=
    launchRun_of_seq M cPost1 (commitAcc1 mPre1 accL) msPost1 h0Post1 (fun g hg => by
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := htPost1 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl)
  have hPostRun2 : RelSim.Run (LaunchStep M cPost2) (LaunchIn cPost2)
      (0, commitAcc2 mPre2 accR) (cPost2.groups.size, msPost2 cPost2.groups.size) :=
    launchRun_of_seq M cPost2 (commitAcc2 mPre2 accR) msPost2 h0Post2 (fun g hg => by
      obtain ⟨fin, hf2, _, hstar, hdone, _⟩ := htPost2 g hg
      refine ⟨fin, hstar, fun j hj => ?_, hf2⟩
      obtain ⟨th, hth⟩ := hdone j (List.mem_range.mp hj)
      rw [hth]; rfl)
  exact ⟨mPre1, mPre2, msPost1 cPost1.groups.size, msPost2 cPost2.groups.size,
    hPreRun1, hPreRun2, hAccEq, hPostRun1, hPostRun2, hEqPost⟩

end AIRLean.Prove
