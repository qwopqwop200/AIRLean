import AIRLean.Prove.Groups
import AIRLean.Model.Grid

/-!
# Inter-threadgroup race freedom and schedule / order independence

`Ctx.crossRace fps = none` checks that no device byte (`c.isTg l = false`) written by one
threadgroup is read or written by another (including dynamic-offset read regions).

This file proves:
1. `crossRace_disjoint`: `c.crossRace fps = none` implies pairwise device-footprint disjointness.
2. `xstar_frame` and `runFp_frame`: a phased run `RunFp B R W` depends only on the start memory's
   values on `R ∪ W`, leaves bytes outside `W` unchanged, and stays valid on any start memory
   agreeing on `R ∪ W`.
3. `runFp_access_bound`: every concrete `PStep` execution from `(S0, m0)` only reads bytes in `R`
   and only writes bytes in `W` (closing the solo-footprint frame argument for `Grid.Indep`).
4. `order_exec_det` and `grid_det_of_runFp`: lifting `RunFp` + pairwise device-footprint
   disjointness into `Grid.dispatch`, giving arbitrary concurrent interleaving determinism
   (`Grid.grid_phased_det`) and arbitrary threadgroup permutation order-independence.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases AIRLean.Epoch AIRLean.Grid
open AIRLean.Sem.Group (Loc MTh CA Out kstep kernel)

/-! ## `Ctx.crossRace` implies pairwise device-footprint disjointness -/

private theorem hmap_get?_insert_ne {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) {k1 k2 : α} (v : β) (hne : k1 ≠ k2) :
    (m.insert k1 v).get? k2 = m.get? k2 := by
  rw [Std.HashMap.get?_insert]
  have hb : (k1 == k2) = false := beq_eq_false_iff_ne.mpr hne
  rw [hb]; rfl

private theorem hmap_get?_insert_eq {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (k : α) (v : β) :
    (m.insert k v).get? k = some v := by
  rw [Std.HashMap.get?_insert, beq_self_eq_true]; rfl

private def WritesInv (c : Ctx) (fps : Array Fp) (done : List Nat)
    (writer : Std.HashMap Loc Nat) (inAlloc : Std.HashMap (Nat × Nat) (Array Nat)) : Prop :=
  (∀ l g, writer.get? l = some g →
    ∀ k, k ≠ g → ∃ h ∈ inAlloc.getD (l.space, l.alloc) #[], h ≠ k) ∧
  (∀ g ∈ done, g < fps.size → ∀ l ∈ fps[g]!.writes, c.isTg l = false →
    writer.get? l = some g)

private theorem inAlloc_insert_pres {inAlloc : Std.HashMap (Nat × Nat) (Array Nat)}
    {k0 : Nat × Nat} {g : Nat}
    (hnd : ∀ p, (inAlloc.getD p #[]).toList.Nodup) :
    let gs := inAlloc.getD k0 #[]
    let inAlloc' := if gs.size < 2 && !gs.contains g then inAlloc.insert k0 (gs.push g) else inAlloc
    (∀ p, (inAlloc'.getD p #[]).toList.Nodup) ∧
    (∀ p (h : Nat), h ∈ inAlloc.getD p #[] → h ∈ inAlloc'.getD p #[]) ∧
    (∀ k, k ≠ g → ∃ h ∈ inAlloc'.getD k0 #[], h ≠ k) := by
  intro gs inAlloc'
  have hmem_push : ∀ (a : Array Nat) (x y : Nat), x ∈ a → x ∈ a.push y := by
    intro a x y hx
    rw [Array.mem_def, Array.toList_push]
    exact List.mem_append_left _ (Array.mem_def.mp hx)
  have hgetD_ins_eq : ∀ (m : Std.HashMap (Nat × Nat) (Array Nat)) k v,
      (m.insert k v).getD k #[] = v := by
    intro m k v
    rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hmap_get?_insert_eq]
    rfl
  have hgetD_ins_ne : ∀ (m : Std.HashMap (Nat × Nat) (Array Nat)) {k1 k2} v, k1 ≠ k2 →
      (m.insert k1 v).getD k2 #[] = m.getD k2 #[] := by
    intro m k1 k2 v hne
    rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
      hmap_get?_insert_ne m v hne, Std.HashMap.get?_eq_getElem?, ← Std.HashMap.getD_eq_getD_getElem?]
  cases hcond : (decide (gs.size < 2) && !gs.contains g) with
  | true =>
    have hlt : gs.size < 2 := by
      cases h1 : decide (gs.size < 2) <;> simp_all
    have hnc : gs.contains g = false := by
      cases h2 : gs.contains g <;> simp_all
    have hnot : g ∉ gs.toList := by
      intro hm
      have hc' : gs.contains g = true := Array.contains_iff_mem.mpr (Array.mem_def.mpr hm)
      rw [hnc] at hc'; cases hc'
    have hia : inAlloc' = inAlloc.insert k0 (gs.push g) := by
      simp only [inAlloc', hcond, ↓reduceIte]
    rw [hia]
    refine ⟨fun p => ?_, fun p h hm => ?_, fun k hk => ?_⟩
    · by_cases hp : p = k0
      · subst hp
        rw [hgetD_ins_eq, Array.toList_push]
        exact List.nodup_append.mpr ⟨hnd p, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun x hx y hy heq => hnot (by simp at hy; subst hy; subst heq; exact hx)⟩
      · rw [hgetD_ins_ne inAlloc _ (Ne.symm hp)]
        exact hnd p
    · by_cases hp : p = k0
      · subst hp
        rw [hgetD_ins_eq]
        exact hmem_push gs h g hm
      · rw [hgetD_ins_ne inAlloc _ (Ne.symm hp)]
        exact hm
    · rw [hgetD_ins_eq]
      exact ⟨g, Array.mem_def.mpr (by rw [Array.toList_push]; simp), Ne.symm hk⟩
  | false =>
    have hia : inAlloc' = inAlloc := by simp only [inAlloc', hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hia]
    refine ⟨hnd, fun _ _ hm => hm, fun k hk => ?_⟩
    cases hct : gs.contains g with
    | true =>
      exact ⟨g, Array.contains_iff_mem.mp hct, Ne.symm hk⟩
    | false =>
      have hsz : 2 ≤ gs.size := by
        rw [hct] at hcond
        cases h1 : decide (gs.size < 2) with
        | true => rw [h1] at hcond; cases hcond
        | false =>
          have : ¬ gs.size < 2 := of_decide_eq_false h1
          omega
      have hnd0 : gs.toList.Nodup := hnd k0
      have hne01 : gs[0] ≠ gs[1] := by
        have hlen : gs.toList.length = gs.size := Array.length_toList
        cases htl : gs.toList with
        | nil => rw [htl] at hlen; simp at hlen; omega
        | cons a rest =>
          cases rest with
          | nil => rw [htl] at hlen; simp at hlen; omega
          | cons b tail =>
            rw [htl, List.nodup_cons] at hnd0
            have ha : gs[0] = a := by
              have := congrArg (fun l => l[0]?) htl
              simp only [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : 0 < gs.size),
                List.getElem?_cons_zero, Option.some.injEq] at this
              exact this
            have hb : gs[1] = b := by
              have := congrArg (fun l => l[1]?) htl
              simp only [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : 1 < gs.size),
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
              exact this
            rw [ha, hb]
            intro heq; subst heq; exact hnd0.1 List.mem_cons_self
      by_cases h0k : gs[0] = k
      · exact ⟨gs[1], Array.getElem_mem (xs := gs) (by omega), fun he => hne01 (h0k.trans he.symm)⟩
      · exact ⟨gs[0], Array.getElem_mem (xs := gs) (by omega), h0k⟩

private theorem except_foldlM_ok {α β ε : Type} {f : β → α → Except ε β} :
    ∀ (l : List α) (b0 b1 : β), l.foldlM f b0 = .ok b1 →
      ∀ (P : List α → β → Prop), P [] b0 →
        (∀ done a b b', P done b → a ∈ l → f b a = .ok b' → P (a :: done) b') →
        ∃ done, (∀ a ∈ l, a ∈ done) ∧ P done b1 := by
  intro l
  induction l with
  | nil =>
    intro b0 b1 h P h0 _
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], fun _ hm => by simp at hm, h0⟩
  | cons x xs ih =>
    intro b0 b1 h P h0 hstep
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hx : f b0 x with
    | error e => rw [hx] at h; cases h
    | ok bmid =>
      rw [hx] at h
      have h1 : P [x] bmid := hstep [] x b0 bmid h0 List.mem_cons_self hx
      obtain ⟨done, hmem, hP⟩ := ih bmid b1 h (fun d b => P (d ++ [x]) b) h1
        (fun d a b b' hd ha hfa => hstep (d ++ [x]) a b b' hd (List.mem_cons_of_mem _ ha) hfa)
      refine ⟨done ++ [x], fun a ha => ?_, hP⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp
      · exact List.mem_append_left _ (hmem a ha')

/-- `Ctx.crossRace fps = none` implies that for any two distinct threadgroups `g ≠ h'`, no device
byte written by `g` is read (directly or via dynamic region) or written by `h'`. -/
theorem crossRace_disjoint {c : Ctx} {fps : Array Fp} (h : c.crossRace fps = none) :
    ∀ g h', g < fps.size → h' < fps.size → g ≠ h' → ∀ l, c.isTg l = false →
      FpW fps[g]! l → ¬ FpR fps[h']! l ∧ ¬ FpW fps[h']! l := by
  unfold Ctx.crossRace at h
  cases hw : c.crossRaceWrites fps with
  | error e => rw [hw] at h; cases h
  | ok st =>
    obtain ⟨writer, inAlloc⟩ := st
    rw [hw] at h; dsimp only at h
    cases hr : c.crossRaceReads fps writer inAlloc with
    | error e => rw [hr] at h; cases h
    | ok u =>
      unfold Ctx.crossRaceWrites at hw
      have hW0 : WritesInv c fps [] {} {} ∧ ∀ p, (({} : Std.HashMap (Nat × Nat) (Array Nat)).getD p #[]).toList.Nodup := by
        refine ⟨⟨fun l g hget => by simp [Std.HashMap.get?_eq_getElem?] at hget,
          fun g hg => by simp at hg⟩, fun p => by simp [Std.HashMap.getD_eq_getD_getElem?]⟩
      obtain ⟨doneG, hdoneG, ⟨hAlloc, hWr⟩, -⟩ :=
        except_foldlM_ok (List.range fps.size) ({}, {}) (writer, inAlloc) hw
          (fun d st => WritesInv c fps d st.1 st.2 ∧ ∀ p, (st.2.getD p #[]).toList.Nodup) hW0
          (fun d g st st' ⟨⟨hAl, hW⟩, hNd⟩ _ hstep => by
            have hIn0 : (∀ l g', st.1.get? l = some g' →
                  ∀ k, k ≠ g' → ∃ h ∈ st.2.getD (l.space, l.alloc) #[], h ≠ k) ∧
                (∀ g' ∈ d, g' < fps.size → ∀ l ∈ fps[g']!.writes, c.isTg l = false →
                  st.1.get? l = some g') ∧
                (∀ l ∈ ([] : List Loc), c.isTg l = false → st.1.get? l = some g) ∧
                (∀ p, (st.2.getD p #[]).toList.Nodup) :=
              ⟨hAl, hW, fun _ hm => by simp at hm, hNd⟩
            obtain ⟨doneL, hdoneL, hAl', hW', hOwn', hNd'⟩ :=
              except_foldlM_ok fps[g]!.writes.toList st st' hstep
                (fun dl st0 =>
                  (∀ l g', st0.1.get? l = some g' →
                    ∀ k, k ≠ g' → ∃ h ∈ st0.2.getD (l.space, l.alloc) #[], h ≠ k) ∧
                  (∀ g' ∈ d, g' < fps.size → ∀ l ∈ fps[g']!.writes, c.isTg l = false →
                    st0.1.get? l = some g') ∧
                  (∀ l ∈ dl, c.isTg l = false → st0.1.get? l = some g) ∧
                  (∀ p, (st0.2.getD p #[]).toList.Nodup))
                hIn0
                (fun dl l (wr0, ia0) (wr1, ia1) ⟨hA0, hW0', hO0, hN0⟩ _ hfl => by
                  dsimp only at hfl
                  cases htg : c.isTg l with
                  | true =>
                    rw [htg] at hfl
                    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfl
                    obtain ⟨rfl, rfl⟩ := hfl
                    refine ⟨hA0, hW0', fun l' hl' hnt => ?_, hN0⟩
                    rcases List.mem_cons.mp hl' with rfl | hl'
                    · rw [htg] at hnt; cases hnt
                    · exact hO0 l' hl' hnt
                  | false =>
                    rw [htg] at hfl
                    simp only [Bool.false_eq_true, ↓reduceIte] at hfl
                    cases hgl : wr0.get? l with
                    | some h0 =>
                      rw [hgl] at hfl
                      dsimp only at hfl
                      cases hne : (h0 != g) with
                      | true =>
                        rw [hne] at hfl
                        simp only [↓reduceIte, throw] at hfl
                        cases hfl
                      | false =>
                        rw [hne] at hfl
                        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                          Prod.mk.injEq] at hfl
                        obtain ⟨rfl, rfl⟩ := hfl
                        have heq : h0 = g := by simpa [bne] using hne
                        subst heq
                        refine ⟨hA0, hW0', fun l' hl' hnt => ?_, hN0⟩
                        rcases List.mem_cons.mp hl' with rfl | hl'
                        · exact hgl
                        · exact hO0 l' hl' hnt
                    | none =>
                      rw [hgl] at hfl
                      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfl
                      obtain ⟨rfl, rfl⟩ := hfl
                      obtain ⟨hN1, hPres, hHas⟩ :=
                        inAlloc_insert_pres (inAlloc := ia0) (k0 := (l.space, l.alloc)) (g := g) hN0
                      refine ⟨fun l' g' hget k hk => ?_, fun g' hg' hlt' l' hl' hnt => ?_,
                        fun l' hl' hnt => ?_, hN1⟩
                      · by_cases hl' : l' = l
                        · subst hl'
                          rw [hmap_get?_insert_eq, Option.some.injEq] at hget
                          subst hget
                          exact hHas k hk
                        · rw [hmap_get?_insert_ne _ _ (Ne.symm hl')] at hget
                          obtain ⟨h1, hm1, hne1⟩ := hA0 l' g' hget k hk
                          exact ⟨h1, hPres _ h1 hm1, hne1⟩
                      · have hprev := hW0' g' hg' hlt' l' hl' hnt
                        have hne : l' ≠ l := fun he => by subst he; rw [hgl] at hprev; cases hprev
                        rw [hmap_get?_insert_ne _ _ (Ne.symm hne)]
                        exact hprev
                      · rcases List.mem_cons.mp hl' with rfl | hl'
                        · exact hmap_get?_insert_eq _ _ _
                        · have hprev := hO0 l' hl' hnt
                          have hne : l' ≠ l := fun he => by subst he; rw [hgl] at hprev; cases hprev
                          rw [hmap_get?_insert_ne _ _ (Ne.symm hne)]
                          exact hprev)
            refine ⟨⟨hAl', fun g' hg' hlt' l hl hnt => ?_⟩, hNd'⟩
            rcases List.mem_cons.mp hg' with rfl | hg'
            · exact hOwn' l (hdoneL l (Std.HashSet.mem_toList.mpr hl)) hnt
            · exact hW' g' hg' hlt' l hl hnt)
      unfold Ctx.crossRaceReads at hr
      obtain ⟨doneR, hdoneR, hRdOk⟩ :=
        except_foldlM_ok (List.range fps.size) () u hr
          (fun d _ => ∀ g ∈ d, g < fps.size →
            (∀ l ∈ fps[g]!.reads, c.isTg l = false → ∀ h0, writer.get? l = some h0 → h0 = g) ∧
            (∀ r ∈ fps[g]!.regions, c.setup.tgAllocs.contains r.2 = false →
              ∀ h0 ∈ inAlloc.getD r #[], h0 = g))
          (fun _ hm => by simp at hm)
          (fun d g _ _ hprev _ hstep => by
            simp only [bind, Except.bind] at hstep
            split at hstep
            · cases hstep
            · rename_i u1 h1
              obtain ⟨dl, hdl, hR1⟩ := except_foldlM_ok fps[g]!.reads.toList () u1 h1
                (fun dl _ => ∀ l ∈ dl, c.isTg l = false → ∀ h0, writer.get? l = some h0 → h0 = g)
                (fun _ hm => by simp at hm)
                (fun dl l _ _ hp _ hfl => by
                  cases htg : c.isTg l with
                  | true =>
                    intro l' hl' hnt h0 hget
                    rcases List.mem_cons.mp hl' with rfl | hl'
                    · rw [htg] at hnt; cases hnt
                    · exact hp l' hl' hnt h0 hget
                  | false =>
                    rw [htg] at hfl
                    simp only [Bool.false_eq_true, ↓reduceIte] at hfl
                    cases hgl : writer.get? l with
                    | none =>
                      intro l' hl' hnt h0 hget
                      rcases List.mem_cons.mp hl' with rfl | hl'
                      · rw [hgl] at hget; cases hget
                      · exact hp l' hl' hnt h0 hget
                    | some hw0 =>
                      rw [hgl] at hfl
                      dsimp only at hfl
                      cases hne : (hw0 != g) with
                      | true =>
                        rw [hne] at hfl
                        simp only [↓reduceIte, throw] at hfl
                        cases hfl
                      | false =>
                        have heq : hw0 = g := by simpa [bne] using hne
                        intro l' hl' hnt h0 hget
                        rcases List.mem_cons.mp hl' with rfl | hl'
                        · rw [hgl, Option.some.injEq] at hget; omega
                        · exact hp l' hl' hnt h0 hget)
              obtain ⟨dr, hdr, hReg1⟩ := except_foldlM_ok fps[g]!.regions.toList () _ hstep
                (fun dr _ => ∀ r ∈ dr, c.setup.tgAllocs.contains r.2 = false →
                  ∀ h0 ∈ inAlloc.getD r #[], h0 = g)
                (fun _ hm => by simp at hm)
                (fun dr r _ _ hp _ hfl => by
                  cases htg : c.setup.tgAllocs.contains r.2 with
                  | true =>
                    intro r' hr' hnt h0 hm0
                    rcases List.mem_cons.mp hr' with rfl | hr'
                    · rw [htg] at hnt; cases hnt
                    · exact hp r' hr' hnt h0 hm0
                  | false =>
                    rw [htg] at hfl
                    simp only [Bool.false_eq_true, ↓reduceIte] at hfl
                    cases hf : Array.find? (fun x => x != g) (inAlloc.getD (r.1, r.2) #[]) with
                    | some h0 => rw [hf] at hfl; cases hfl
                    | none =>
                      intro r' hr' hnt h0 hm0
                      rcases List.mem_cons.mp hr' with rfl | hr'
                      · exact Classical.byContradiction fun hne => by
                          have hbm : (h0 != g) = true := by simp [hne]
                          have hno := Array.find?_eq_none.mp hf h0 hm0
                          rw [hbm] at hno; exact hno rfl
                      · exact hp r' hr' hnt h0 hm0)
              intro g' hg' hlt'
              rcases List.mem_cons.mp hg' with rfl | hg'
              · exact ⟨fun l hl => hR1 l (hdl l (Std.HashSet.mem_toList.mpr hl)),
                  fun r hr => hReg1 r (hdr r (Array.mem_toList_iff.mpr hr))⟩
              · exact hprev g' hg' hlt')
      intro g h' hg hh hne l hntg hw_g
      have hwg : writer.get? l = some g := hWr g (hdoneG g (List.mem_range.mpr hg)) hg l hw_g hntg
      obtain ⟨hRd_h, hReg_h⟩ := hRdOk h' (hdoneR h' (List.mem_range.mpr hh)) hh
      refine ⟨fun hr_h => ?_, fun hw_h => ?_⟩
      · rcases hr_h with hrd | hreg
        · exact hne (hRd_h l hrd hntg g hwg)
        · have hntg' : c.setup.tgAllocs.contains l.alloc = false := by
            simpa [Ctx.isTg] using hntg
          obtain ⟨h0, hm0, hne0⟩ := hAlloc l g hwg h' (Ne.symm hne)
          exact hne0 (hReg_h (l.space, l.alloc) hreg hntg' h0 hm0)
      · have hwh : writer.get? l = some h' :=
          hWr h' (hdoneG h' (List.mem_range.mpr hh)) hh l hw_h hntg
        rw [hwg, Option.some.injEq] at hwh
        exact hne hwh

/-! ## Frame and access-bound lemmas for `RunFp` -/

section Frame
variable {σ α V ι T C R : Type} [DecidableEq α] [DecidableEq ι]
variable (K : Kernel σ α V ι T C R Nat)

/-- `Phases.replay`'s thread state does not depend on the initial memory `m0`. -/
theorem replay_fst_indep (i : ι) (s0 : σ) (m1 m2 : α → V) :
    ∀ h : List (Ev V T C ι), ∀ {s : σ},
      (∃ mi1, replay K i (s0, m1) h = some (s, mi1)) →
      ∃ mi2, replay K i (s0, m2) h = some (s, mi2) := by
  intro h
  induction h with
  | nil =>
    intro s ⟨mi1, h1⟩
    simp only [replay, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, _⟩ := h1
    exact ⟨m2, rfl⟩
  | cons e h ih =>
    intro s ⟨mi1, h1⟩
    rw [replay_cons] at h1 ⊢
    cases hr : replay K i (s0, m1) h with
    | none => rw [hr] at h1; cases h1
    | some p =>
      obtain ⟨s1, m1'⟩ := p
      rw [hr] at h1
      obtain ⟨m2', h2⟩ := ih ⟨m1', hr⟩
      rw [h2]
      dsimp only [Option.bind] at h1 ⊢
      unfold rstep at h1 ⊢
      cases hs : K.step s1 <;> cases e <;> simp [hs] at h1 ⊢
      all_goals exact h1.1

theorem hreads_mem_indep (S0 : ι → σ) (m1 m2 : α → V) (i : ι) (h : List (Ev V T C ι)) (a : α) :
    HReads K S0 m1 i h a ↔ HReads K S0 m2 i h a := by
  constructor <;> rintro ⟨q, e, p, s, mi, k, hq, hrp, hst⟩
  · obtain ⟨mi2, hrp2⟩ := replay_fst_indep K i (S0 i) m1 m2 p ⟨mi, hrp⟩
    exact ⟨q, e, p, s, mi2, k, hq, hrp2, hst⟩
  · obtain ⟨mi1, hrp1⟩ := replay_fst_indep K i (S0 i) m2 m1 p ⟨mi, hrp⟩
    exact ⟨q, e, p, s, mi1, k, hq, hrp1, hst⟩

theorem hwrites_mem_indep (S0 : ι → σ) (m1 m2 : α → V) (i : ι) (h : List (Ev V T C ι)) (a : α) :
    HWrites K S0 m1 i h a ↔ HWrites K S0 m2 i h a := by
  constructor <;> rintro ⟨q, e, p, s, mi, v, n, hq, hrp, hst⟩
  · obtain ⟨mi2, hrp2⟩ := replay_fst_indep K i (S0 i) m1 m2 p ⟨mi, hrp⟩
    exact ⟨q, e, p, s, mi2, v, n, hq, hrp2, hst⟩
  · obtain ⟨mi1, hrp1⟩ := replay_fst_indep K i (S0 i) m2 m1 p ⟨mi, hrp⟩
    exact ⟨q, e, p, s, mi1, v, n, hq, hrp1, hst⟩

theorem raceFree_mem_indep (S0 : ι → σ) (m1 m2 : α → V) (H : ι → List (Ev V T C ι)) :
    RaceFree K S0 m1 H ↔ RaceFree K S0 m2 H := by
  constructor <;> intro hrf i hi j hj hij a hw
  · obtain ⟨h1, h2⟩ := hrf i hi j hj hij a ((hwrites_mem_indep K S0 m1 m2 i (H i) a).mpr hw)
    exact ⟨fun hr => h1 ((hreads_mem_indep K S0 m1 m2 j (H j) a).mpr hr),
      fun hw' => h2 ((hwrites_mem_indep K S0 m1 m2 j (H j) a).mpr hw')⟩
  · obtain ⟨h1, h2⟩ := hrf i hi j hj hij a ((hwrites_mem_indep K S0 m1 m2 i (H i) a).mp hw)
    exact ⟨fun hr => h1 ((hreads_mem_indep K S0 m1 m2 j (H j) a).mp hr),
      fun hw' => h2 ((hwrites_mem_indep K S0 m1 m2 j (H j) a).mp hw')⟩

/-- Framing an instrumented execution `XStar`: replacing start memory `m1` with `m2` agreeing on
every byte read in `c.H` replays step-for-step with identical thread states and histories, writing
the same values to written bytes and keeping `m2` elsewhere. -/
theorem xstar_frame {S0 : ι → σ} {m1 m2 : α → V} {c : XCfg σ α V T C ι}
    (h : XStar K (XCfg.start S0 m1) c)
    (hag : ∀ i ∈ K.ids, ∀ a, HReads K S0 m1 i (c.H i) a → m2 a = m1 a) :
    ∃ m2', XStar K (XCfg.start S0 m2) ⟨c.S, m2', c.H⟩ ∧
      ∀ a, ((∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a) → m2' a = c.m a) ∧
           ((∀ i ∈ K.ids, ¬ HWrites K S0 m1 i (c.H i) a) → m2' a = m2 a ∧ c.m a = m1 a) := by
  have haux : ∀ {c : XCfg σ α V T C ι} (hx : XStar K (XCfg.start S0 m1) c),
      (∀ i ∈ K.ids, ∀ a, HReads K S0 m1 i (c.H i) a → m2 a = m1 a) →
      ∃ m2', XStar K (XCfg.start S0 m2) ⟨c.S, m2', c.H⟩ ∧
        ∀ a, ((∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a) → m2' a = c.m a) ∧
             ((∀ i ∈ K.ids, ¬ HWrites K S0 m1 i (c.H i) a) → m2' a = m2 a ∧ c.m a = m1 a) := by
    intro c hx
    induction hx with
    | refl =>
      intro _
      refine ⟨m2, Star.refl _, fun a => ⟨fun ⟨i, _, hw⟩ => ?_, fun _ => ⟨rfl, rfl⟩⟩⟩
      obtain ⟨q, e, p, _, _, _, _, hq, _, _⟩ := hw
      cases q <;> simp [XCfg.start] at hq
    | @tail b c hxb hs ih =>
      intro hagc
      have hwf := xstar_inv K S0 m1 hxb
      cases hs with
      | @rd S m H i a k hi hst =>
        obtain ⟨mi, hrep⟩ := (hwf.1 i hi).1
        have hRa : HReads K S0 m1 i (upd H i (.rd (m a) :: H i) i) a := by
          simp only [upd_same]
          exact ⟨[], .rd (m a), H i, S i, mi, k, rfl, hrep, hst⟩
        have hagb : ∀ j ∈ K.ids, ∀ a', HReads K S0 m1 j (H j) a' → m2 a' = m1 a' := by
          intro j hj a' ⟨q, e, p, s, mj, kk, hq, hrp, hst'⟩
          apply hagc j hj a'
          dsimp only
          by_cases hji : j = i
          · subst hji
            simp only [upd_same]
            exact ⟨.rd (m a) :: q, e, p, s, mj, kk, by simp [hq], hrp, hst'⟩
          · rw [upd_other _ _ hji]
            exact ⟨q, e, p, s, mj, kk, hq, hrp, hst'⟩
        obtain ⟨m2', hx2, hm2⟩ := ih hagb
        have hma : m2' a = m a := by
          by_cases hw : ∃ j ∈ K.ids, HWrites K S0 m1 j (H j) a
          · exact (hm2 a).1 hw
          · have hnw : ∀ j ∈ K.ids, ¬ HWrites K S0 m1 j (H j) a := fun j hj h => hw ⟨j, hj, h⟩
            obtain ⟨h1, h2⟩ := (hm2 a).2 hnw
            dsimp only at h2
            rw [h1, h2]; exact hagc i hi a hRa
        have hstep2 : XStep K ⟨S, m2', H⟩ ⟨upd S i (k (m a)), m2', upd H i (.rd (m a) :: H i)⟩ := by
          rw [← hma]; exact XStep.rd hi hst
        refine ⟨m2', Star.tail hx2 hstep2, fun a' => ?_⟩
        have hw_iff : (∃ j ∈ K.ids, HWrites K S0 m1 j (upd H i (.rd (m a) :: H i) j) a') ↔
            (∃ j ∈ K.ids, HWrites K S0 m1 j (H j) a') := by
          constructor
          · rintro ⟨j, hj, ⟨q, e, p, s, mj, v, n, hq, hrp, hwr⟩⟩
            by_cases hji : j = i
            · subst hji
              simp only [upd_same] at hq
              rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
              · rw [hrep] at hrp; cases hrp; rw [hst] at hwr; cases hwr
              · exact ⟨j, hj, q', e, p, s, mj, v, n, hq', hrp, hwr⟩
            · rw [upd_other _ _ hji] at hq
              exact ⟨j, hj, q, e, p, s, mj, v, n, hq, hrp, hwr⟩
          · rintro ⟨j, hj, ⟨q, e, p, s, mj, v, n, hq, hrp, hwr⟩⟩
            by_cases hji : j = i
            · subst hji
              exact ⟨j, hj, .rd (m a) :: q, e, p, s, mj, v, n, by simp [upd_same, hq], hrp, hwr⟩
            · exact ⟨j, hj, q, e, p, s, mj, v, n, by rw [upd_other _ _ hji]; exact hq, hrp, hwr⟩
        exact ⟨fun hw => (hm2 a').1 (hw_iff.mp hw),
          fun hnw => (hm2 a').2 (fun j hj hw =>
            let ⟨j', hj', hw'⟩ := hw_iff.mpr ⟨j, hj, hw⟩
            hnw j' hj' hw')⟩
      | @wr S m H i a v n hi hst =>
        obtain ⟨mi, hrep⟩ := (hwf.1 i hi).1
        have hagb : ∀ j ∈ K.ids, ∀ a', HReads K S0 m1 j (H j) a' → m2 a' = m1 a' := by
          intro j hj a' ⟨q, e, p, s, mj, kk, hq, hrp, hst'⟩
          apply hagc j hj a'
          dsimp only
          by_cases hji : j = i
          · subst hji
            simp only [upd_same]
            exact ⟨.wr :: q, e, p, s, mj, kk, by simp [hq], hrp, hst'⟩
          · rw [upd_other _ _ hji]
            exact ⟨q, e, p, s, mj, kk, hq, hrp, hst'⟩
        obtain ⟨m2', hx2, hm2⟩ := ih hagb
        have hstep2 : XStep K ⟨S, m2', H⟩ ⟨upd S i n, upd m2' a v, upd H i (.wr :: H i)⟩ :=
          XStep.wr hi hst
        refine ⟨upd m2' a v, Star.tail hx2 hstep2, fun a' => ?_⟩
        by_cases haa : a' = a
        · subst haa
          have hWa : HWrites K S0 m1 i (upd H i (.wr :: H i) i) a' := by
            simp only [upd_same]
            exact ⟨[], .wr, H i, S i, mi, v, n, rfl, hrep, hst⟩
          exact ⟨fun _ => by simp [upd_same], fun hnw => absurd hWa (hnw i hi)⟩
        · dsimp only
          rw [upd_other _ _ haa, upd_other _ _ haa]
          have hw_iff : (∃ j ∈ K.ids, HWrites K S0 m1 j (upd H i (.wr :: H i) j) a') ↔
              (∃ j ∈ K.ids, HWrites K S0 m1 j (H j) a') := by
            constructor
            · rintro ⟨j, hj, ⟨q, e, p, s, mj, v', n', hq, hrp, hwr⟩⟩
              by_cases hji : j = i
              · subst hji
                simp only [upd_same] at hq
                rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
                · rw [hrep] at hrp; cases hrp; rw [hst] at hwr; cases hwr; exact (haa rfl).elim
                · exact ⟨j, hj, q', e, p, s, mj, v', n', hq', hrp, hwr⟩
              · rw [upd_other _ _ hji] at hq
                exact ⟨j, hj, q, e, p, s, mj, v', n', hq, hrp, hwr⟩
            · rintro ⟨j, hj, ⟨q, e, p, s, mj, v', n', hq, hrp, hwr⟩⟩
              by_cases hji : j = i
              · subst hji
                exact ⟨j, hj, .wr :: q, e, p, s, mj, v', n', by simp [upd_same, hq], hrp, hwr⟩
              · exact ⟨j, hj, q, e, p, s, mj, v', n', by rw [upd_other _ _ hji]; exact hq, hrp, hwr⟩
          exact ⟨fun hw => (hm2 a').1 (hw_iff.mp hw),
            fun hnw => (hm2 a').2 (fun j hj hw =>
              let ⟨j', hj', hw'⟩ := hw_iff.mpr ⟨j, hj, hw⟩
              hnw j' hj' hw')⟩
      | @coll S m H g t hex hall =>
        have hfireH_ext : ∀ j, fireH K S H g t j = H j ∨
            ∃ c0, part K S g j = some c0 ∧ fireH K S H g t j = .coll (t, part K S g) :: H j := by
          intro j
          unfold fireH
          cases hp : part K S g j with
          | none => exact .inl rfl
          | some c0 => exact .inr ⟨c0, rfl, rfl⟩
        have hagb : ∀ j ∈ K.ids, ∀ a', HReads K S0 m1 j (H j) a' → m2 a' = m1 a' := by
          intro j hj a' ⟨q, e, p, s, mj, kk, hq, hrp, hst'⟩
          apply hagc j hj a'
          dsimp only
          rcases hfireH_ext j with heq | ⟨_, _, heq⟩
          · rw [heq]; exact ⟨q, e, p, s, mj, kk, hq, hrp, hst'⟩
          · rw [heq]; exact ⟨.coll (t, part K S g) :: q, e, p, s, mj, kk, by simp [hq], hrp, hst'⟩
        obtain ⟨m2', hx2, hm2⟩ := ih hagb
        refine ⟨m2', Star.tail hx2 (XStep.coll hex hall), fun a' => ?_⟩
        have hw_iff : (∃ j ∈ K.ids, HWrites K S0 m1 j (fireH K S H g t j) a') ↔
            (∃ j ∈ K.ids, HWrites K S0 m1 j (H j) a') := by
          constructor
          · rintro ⟨j, hj, ⟨q, e, p, s, mj, v', n', hq, hrp, hwr⟩⟩
            rcases hfireH_ext j with heq | ⟨c0, hp, heq⟩
            · rw [heq] at hq; exact ⟨j, hj, q, e, p, s, mj, v', n', hq, hrp, hwr⟩
            · rw [heq] at hq
              rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
              · obtain ⟨mj0, hrep0⟩ := (hwf.1 j hj).1
                rw [hrep0] at hrp; cases hrp
                obtain ⟨_, _, _, _, hst0⟩ := part_eq_some K hp
                rw [hst0] at hwr; cases hwr
              · exact ⟨j, hj, q', e, p, s, mj, v', n', hq', hrp, hwr⟩
          · rintro ⟨j, hj, ⟨q, e, p, s, mj, v', n', hq, hrp, hwr⟩⟩
            rcases hfireH_ext j with heq | ⟨_, _, heq⟩
            · exact ⟨j, hj, q, e, p, s, mj, v', n', by rw [heq]; exact hq, hrp, hwr⟩
            · exact ⟨j, hj, .coll (t, part K S g) :: q, e, p, s, mj, v', n',
                by rw [heq, hq]; rfl, hrp, hwr⟩
        exact ⟨fun hw => (hm2 a').1 (hw_iff.mp hw),
          fun hnw => (hm2 a').2 (fun j hj hw =>
            let ⟨j', hj', hw'⟩ := hw_iff.mpr ⟨j, hj, hw⟩
            hnw j' hj' hw')⟩
  exact haux h hag

end Frame

/-- Framing a whole phased run `RunFp`: replacing start memory `m1` with `m2` agreeing on `R ∪ W`
gives a `RunFp` with identical final thread states, identical final bytes on `W`, and `m2`
unchanged outside `W`. -/
theorem runFp_frame {σ T C R' : Type} {B R W : Loc → Prop}
    {K : Kernel σ Loc UInt8 Nat T C R' Nat} {S0 : Nat → σ} {m1 m2 : Loc → UInt8}
    {fin1 : Config σ Loc UInt8 Nat} (h : RunFp B R W K S0 m1 fin1)
    (hag : ∀ a, R a ∨ W a → m2 a = m1 a) :
    ∃ m2', RunFp B R W K S0 m2 (fin1.1, m2') ∧
      ∀ a, (W a → m2' a = fin1.2 a) ∧ (¬ W a → m2' a = m2 a ∧ fin1.2 a = m1 a) := by
  induction h generalizing m2 with
  | @last S0 m1 c hx hh hrf hin hR hW =>
    obtain ⟨m2', hx2, hm2⟩ := xstar_frame K hx (fun i hi a hr => hag a (.inl (hR i hi a hr)))
    refine ⟨m2', .last ⟨c.S, m2', c.H⟩ hx2 hh
      ((raceFree_mem_indep K S0 m1 m2 c.H).mp hrf)
      (fun i hi a ha => hin i hi a (ha.imp (hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr
        (hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr))
      (fun i hi a hr => hR i hi a ((hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr hr))
      (fun i hi a hw => hW i hi a ((hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr hw)),
      fun a => ?_⟩
    refine ⟨fun hwa => ?_, fun hnwa => (hm2 a).2 (fun i hi hw => hnwa (hW i hi a hw))⟩
    by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a
    · exact (hm2 a).1 hw
    · obtain ⟨h1, h2⟩ := (hm2 a).2 (fun i hi h => hw ⟨i, hi, h⟩)
      dsimp only; rw [h1, h2]; exact hag a (.inr hwa)
  | @next S0 m1 fin1 c t hx hb hrf hin hR hW _ ih =>
    obtain ⟨m2', hx2, hm2⟩ := xstar_frame K hx (fun i hi a hr => hag a (.inl (hR i hi a hr)))
    have hag_mid : ∀ a, R a ∨ W a → m2' a = c.m a := by
      intro a ha
      by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a
      · exact (hm2 a).1 hw
      · obtain ⟨h1, h2⟩ := (hm2 a).2 (fun i hi h => hw ⟨i, hi, h⟩)
        rw [h1, h2]; exact hag a ha
    obtain ⟨m2f, hrest2, hmf⟩ := ih hag_mid
    refine ⟨m2f, .next ⟨c.S, m2', c.H⟩ t hx2 hb
      ((raceFree_mem_indep K S0 m1 m2 c.H).mp hrf)
      (fun i hi a ha => hin i hi a (ha.imp (hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr
        (hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr))
      (fun i hi a hr => hR i hi a ((hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr hr))
      (fun i hi a hw => hW i hi a ((hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr hw))
      hrest2, fun a => ?_⟩
    refine ⟨(hmf a).1, fun hnwa => ?_⟩
    obtain ⟨hf1, hf2⟩ := (hmf a).2 hnwa
    obtain ⟨hm1, hm2c⟩ := (hm2 a).2 (fun i hi hw => hnwa (hW i hi a hw))
    exact ⟨hf1.trans hm1, hf2.trans hm2c⟩

/-- A `RunFp` leaves every byte outside `W` unchanged. -/
theorem runFp_unchanged {σ T C R' : Type} {B R W : Loc → Prop}
    {K : Kernel σ Loc UInt8 Nat T C R' Nat} {S0 : Nat → σ} {m0 : Loc → UInt8}
    {fin : Config σ Loc UInt8 Nat} (h : RunFp B R W K S0 m0 fin) {a : Loc} (hnw : ¬ W a) :
    fin.2 a = m0 a := by
  obtain ⟨_, _, hm⟩ := runFp_frame h (m2 := m0) (fun _ _ => rfl)
  exact ((hm a).2 hnw).2

/-- Every concrete `PStep` execution of a `RunFp` threadgroup from `(S0, m0)` only reads bytes in
`R` and only writes bytes in `W`. -/
theorem runFp_access_bound {σ T C R' : Type} {B R W : Loc → Prop}
    {K : Kernel σ Loc UInt8 Nat T C R' Nat} (hne : K.ids ≠ [])
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (hr : RunFp B R W K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → ∀ i ∈ K.ids,
      (∀ a k, K.step (d.1 i) = .rd a k → R a) ∧
      (∀ a v n, K.step (d.1 i) = .wr a v n → W a) := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  have epoch_bound : ∀ {S0 : Nat → σ} {m0 : Loc → UInt8} {c : XCfg σ Loc UInt8 T C Nat}
      (hx : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFree K S0 m0 c.H)
      (hR : ∀ i ∈ K.ids, ∀ a, HReads K S0 m0 i (c.H i) a → R a)
      (hW : ∀ i ∈ K.ids, ∀ a, HWrites K S0 m0 i (c.H i) a → W a)
      {d : Config σ Loc UInt8 Nat} (hd : Star (WStep K) (S0, m0) d),
      ∀ i ∈ K.ids,
        (∀ a k, K.step (d.1 i) = .rd a k → R a) ∧
        (∀ a v n, K.step (d.1 i) = .wr a v n → W a) := by
    intro S0 m0 c hx hcs hrf hR hW d hd i hi
    obtain ⟨y, hy, rfl⟩ := Phases.lift K (XCfg.start S0 m0) hd
    obtain ⟨hsuf, hmem⟩ := Phases.track K hx hcs hrf hy
    have hcmem := (Phases.self_track K hrf hx (fun j _ => List.suffix_refl _)).1
    obtain ⟨mi, hrep, _⟩ := hmem.1 i hi
    obtain ⟨mc, hrc, _⟩ := hcmem.1 i hi
    refine ⟨fun a k hst => ?_, fun a v n hst => ?_⟩
    · rcases suffix_cases (hsuf i hi) with heq | ⟨q, e, hce⟩
      · rw [heq] at hrep; rw [hrep] at hrc
        simp only [Option.some.injEq, Prod.mk.injEq] at hrc
        dsimp only at hst
        rcases hcs i hi with h1 | ⟨t, n, h1⟩
        · rw [← hrc.1] at h1; rw [h1] at hst; cases hst
        · rw [← hrc.1] at h1; rw [h1] at hst; cases hst
      · exact hR i hi a ⟨q, e, y.H i, y.S i, mi, k, hce, hrep, hst⟩
    · rcases suffix_cases (hsuf i hi) with heq | ⟨q, e, hce⟩
      · rw [heq] at hrep; rw [hrep] at hrc
        simp only [Option.some.injEq, Prod.mk.injEq] at hrc
        dsimp only at hst
        rcases hcs i hi with h1 | ⟨t, n', h1⟩
        · rw [← hrc.1] at h1; rw [h1] at hst; cases hst
        · rw [← hrc.1] at h1; rw [h1] at hst; cases hst
      · exact hW i hi a ⟨q, e, y.H i, y.S i, mi, v, n, hce, hrep, hst⟩
  induction hr with
  | @last S0 m0 c hx hh hrf _ hR hW =>
    intro d hd i hi
    have hcs : Stopped K c.S := fun j hj => Or.inl (hh j hj)
    rcases star_split K hd with h1 | ⟨y, t, hy, hbar, _⟩
    · exact epoch_bound hx hcs hrf hR hW h1 i hi
    · have heq := epoch_det K hx hcs hrf hy (fun j hj => Or.inr ⟨t, hbar j hj⟩)
      obtain ⟨n, hn⟩ := hbar i0 hi0
      rw [heq] at hn; rw [hh i0 hi0] at hn; cases hn
  | @next S0 m0 fin c t hx hb hrf _ hR hW _ ih =>
    intro d hd i hi
    have hcs : Stopped K c.S := fun j hj => Or.inr ⟨t, hb j hj⟩
    rcases star_split K hd with h1 | ⟨y, t', hy, hbar, hrest⟩
    · exact epoch_bound hx hcs hrf hR hW h1 i hi
    · have heq := epoch_det K hx hcs hrf hy (fun j hj => Or.inr ⟨t', hbar j hj⟩)
      rw [heq] at hrest
      exact ih d hrest i hi

/-! ## Arbitrary threadgroup permutation order-independence -/

/-- A sequential execution of threadgroups in order `order` from `m0` to `mf`: each threadgroup
`g` in `order` starts with device bytes equal to the previous threadgroup's final device bytes
(and arbitrary threadgroup-memory bytes), runs under any `Phases.PStep` schedule to completion,
and leaves its final device bytes for the next threadgroup. -/
inductive OrderExec (c : Ctx) (M : Type) [Inhabited M] :
    List Nat → (Loc → UInt8) → (Loc → UInt8) → Prop
  | nil (m : Loc → UInt8) : OrderExec c M [] m m
  | cons {g : Nat} {gs : List Nat} {m mStart mf : Loc → UInt8}
      {d : Config (MTh CTh M) Loc UInt8 Nat} :
      (∀ l, c.isTg l = false → mStart l = m l) →
      Star (PStep (c.kernelOf M g)) (c.start M g, mStart) d →
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) →
      OrderExec c M gs d.2 mf →
      OrderExec c M (g :: gs) m mf

/-- Every instrumented `XStar` execution projects to an interval `Star (PStep K)` execution. -/
theorem xstar_to_pstep {σ T C R : Type} {K : Kernel σ Loc UInt8 Nat T C R Nat}
    {c d : XCfg σ Loc UInt8 T C Nat} (h : XStar K c d) :
    Star (PStep K) (c.S, c.m) (d.S, d.m) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih =>
    refine Star.tail ih (PStep.within ?_)
    cases hs with
    | rd hi hst => exact WStep.rd hi hst
    | wr hi hst => exact WStep.wr hi hst
    | coll hex hall => exact WStep.coll hex hall

theorem run_to_pstep {σ T C R : Type} {K : Kernel σ Loc UInt8 Nat T C R Nat}
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (hr : Run K S0 m0 fin) : Star (PStep K) (S0, m0) fin := by
  induction hr with
  | last _ hx _ _ => exact xstar_to_pstep hx
  | next _ _ hx hb _ _ ih =>
    exact Star.trans (Star.tail (xstar_to_pstep hx) (PStep.bar hb)) ih

/-- **Order independence of sequential threadgroups**: any permutation `order` of
`0 ..< c.groups.size` run sequentially (with arbitrary threadgroup-memory contents and any
per-threadgroup `Phases.PStep` schedule) produces the exact same final device memory as the
index-order run `ms c.groups.size`. -/
theorem order_exec_det {c : Ctx} (M : Type) [Inhabited M] {m0 : Loc → UInt8}
    {ms : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    (hms0 : ms 0 = m0)
    (hdisj : ∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a,
      c.isTg a = false → Wg g a → ¬ Rg h a ∧ ¬ Wg h a)
    (hgr : ∀ g < c.groups.size, ∀ tm : Loc → UInt8,
      ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g) (fun l => if c.isTg l then tm l else ms g l) fin ∧
      ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
    {order : List Nat} (hnd : order.Nodup)
    (hmem : ∀ g, g ∈ order ↔ g < c.groups.size)
    {mf : Loc → UInt8} (hex : OrderExec c M order m0 mf) :
    ∀ a, c.isTg a = false → mf a = ms c.groups.size a := by
  have hgr0 : ∀ g < c.groups.size, ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g) (ms g) fin ∧
      ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
    intro g hg
    obtain ⟨fin, hf2, hrf, hdn⟩ := hgr g hg (ms g)
    have hmeq : (fun l => if c.isTg l then ms g l else ms g l) = ms g := funext fun l => by simp
    rw [hmeq] at hrf
    exact ⟨fin, hf2, hrf, hdn⟩
  have hstep_unchanged : ∀ g (hg : g < c.groups.size) a, c.isTg a = false → ¬ Wg g a →
      ms (g + 1) a = ms g a := by
    intro g hg a hnt hnw
    obtain ⟨fin, hf2, hrf, -⟩ := hgr0 g hg
    rw [← hf2 a hnt]; exact runFp_unchanged hrf hnw
  have hprefix : ∀ k ≤ c.groups.size, ∀ a, c.isTg a = false → (∀ h < k, ¬ Wg h a) → ms k a = m0 a := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact congrFun hms0 _
    | succ k ih =>
      intro hk a hnt hnw
      rw [hstep_unchanged k (by omega) a hnt (hnw k (by omega))]
      exact ih (by omega) a hnt (fun h hh => hnw h (by omega))
  have hkeep : ∀ g (hg : g < c.groups.size) a, c.isTg a = false → Wg g a →
      ∀ k, g < k → k ≤ c.groups.size → ms k a = ms (g + 1) a := by
    intro g hg a hnt hwg k
    induction k with
    | zero => intro hlt; omega
    | succ k ih =>
      intro hlt hle
      by_cases hkg : k = g
      · subst hkg; rfl
      · have hnw : ¬ Wg k a := (hdisj g k hg (by omega) (by omega) a hnt hwg).2
        rw [hstep_unchanged k (by omega) a hnt hnw]
        exact ih (by omega) (by omega)
  have hwalk : ∀ (rest done : List Nat) (mCur mf : Loc → UInt8),
      OrderExec c M rest mCur mf →
      rest.Nodup → (∀ g ∈ rest, g < c.groups.size) → (∀ g ∈ done, g < c.groups.size) →
      (∀ g ∈ rest, g ∉ done) →
      (∀ a, c.isTg a = false →
        (∀ g ∈ done, Wg g a → mCur a = ms (g + 1) a) ∧
        ((∀ g ∈ done, ¬ Wg g a) → mCur a = m0 a)) →
      ∀ a, c.isTg a = false →
        (∀ g ∈ rest ++ done, Wg g a → mf a = ms (g + 1) a) ∧
        ((∀ g ∈ rest ++ done, ¬ Wg g a) → mf a = m0 a) := by
    intro rest
    induction rest with
    | nil =>
      intro done mCur mf hex' _ _ _ _ hinv
      cases hex'
      exact hinv
    | cons g gs ih =>
      intro done mCur mf hex' hnd' hlt' hdlt hdisj_done hinv
      cases hex' with
      | @cons _ _ _ mStart _ d hdev hst hhalt hrest =>
        have hg : g < c.groups.size := hlt' g List.mem_cons_self
        have hnd_cons := List.nodup_cons.mp hnd'
        obtain ⟨fin, hf2, hrf, hdn⟩ := hgr g hg mStart
        have hag : ∀ a, Rg g a ∨ Wg g a → mStart a = (if c.isTg a then mStart a else ms g a) := by
          intro a ha
          cases ht : c.isTg a with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hdev a ht]
            have hnw_done : ∀ h ∈ done, ¬ Wg h a := by
              intro h hh hwh
              have hhg : h ≠ g := fun he => hdisj_done g List.mem_cons_self (he ▸ hh)
              have hhlt : h < c.groups.size := hdlt h hh
              rcases ha with hr | hw
              · exact (hdisj h g hhlt hg hhg a ht hwh).1 hr
              · exact (hdisj h g hhlt hg hhg a ht hwh).2 hw
            have hnw_pre : ∀ h < g, ¬ Wg h a := by
              intro h hh hwh
              rcases ha with hr | hw
              · exact (hdisj h g (by omega) hg (by omega) a ht hwh).1 hr
              · exact (hdisj h g (by omega) hg (by omega) a ht hwh).2 hw
            rw [(hinv a ht).2 hnw_done, hprefix g (by omega) a ht hnw_pre]
        obtain ⟨m2', hrf', hm2'⟩ := runFp_frame hrf hag
        have hd_eq : d.2 = m2' := (group_end hrf'.toRunIn hdn hst hhalt).2
        have hinv' : ∀ a, c.isTg a = false →
            (∀ h ∈ g :: done, Wg h a → d.2 a = ms (h + 1) a) ∧
            ((∀ h ∈ g :: done, ¬ Wg h a) → d.2 a = m0 a) := by
          intro a ht
          rw [hd_eq]
          refine ⟨fun h hh hwh => ?_, fun hnw => ?_⟩
          · rcases List.mem_cons.mp hh with rfl | hh'
            · rw [(hm2' a).1 hwh, hf2 a ht]
            · have hhg : h ≠ g := fun he => hdisj_done g List.mem_cons_self (he ▸ hh')
              have hnwg : ¬ Wg g a := (hdisj h g (hdlt h hh') hg hhg a ht hwh).2
              rw [((hm2' a).2 hnwg).1, hdev a ht]
              exact (hinv a ht).1 h hh' hwh
          · have hnwg : ¬ Wg g a := hnw g List.mem_cons_self
            rw [((hm2' a).2 hnwg).1, hdev a ht]
            exact (hinv a ht).2 (fun h hh => hnw h (List.mem_cons_of_mem _ hh))
        have hres := ih (g :: done) d.2 mf hrest hnd_cons.2
          (fun h hh => hlt' h (List.mem_cons_of_mem _ hh))
          (fun h hh => by
            rcases List.mem_cons.mp hh with rfl | hh'
            · exact hg
            · exact hdlt h hh')
          (fun h hh hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hnd_cons.1 hh
            · exact hdisj_done h (List.mem_cons_of_mem _ hh) hm')
          hinv'
        intro a ht
        obtain ⟨h1, h2⟩ := hres a ht
        have hmem_iff : ∀ x, x ∈ (g :: gs) ++ done ↔ x ∈ gs ++ g :: done := fun x => by
          simp [List.mem_append, List.mem_cons, or_left_comm]
        exact ⟨fun h hh => h1 h ((hmem_iff h).mp hh),
          fun hnw => h2 (fun h hh => hnw h ((hmem_iff h).mpr hh))⟩
  have hfin := hwalk order [] m0 mf hex hnd (fun g hg => (hmem g).mp hg)
    (fun _ h => by simp at h) (fun _ _ h => by simp at h)
    (fun a _ => ⟨fun _ h => by simp at h, fun _ => rfl⟩)
  intro a ht
  obtain ⟨h1, h2⟩ := hfin a ht
  by_cases hexW : ∃ g < c.groups.size, Wg g a
  · obtain ⟨g, hg, hwg⟩ := hexW
    rw [h1 g (by simp [(hmem g).mpr hg]) hwg]
    symm
    exact hkeep g hg a ht hwg c.groups.size (by omega) (Nat.le_refl _)
  · have hnw : ∀ g < c.groups.size, ¬ Wg g a := fun g hg h => hexW ⟨g, hg, h⟩
    rw [h2 (fun g hg => hnw g ((hmem g).mp (by simpa using hg)))]
    symm
    exact hprefix c.groups.size (Nat.le_refl _) a ht hnw

/-! ## Lifting into `Grid.dispatch` for concurrent interleaving determinism -/

/-- Threadgroup-memory locations (`isTg l = true`). -/
abbrev TgLoc (isTg : Loc → Bool) := { l : Loc // isTg l = true }

/-- Device-memory locations (`isTg l = false`). -/
abbrev DevLoc (isTg : Loc → Bool) := { l : Loc // isTg l = false }

/-- Split a `Loc` into threadgroup or device address. -/
def splitLoc (isTg : Loc → Bool) (l : Loc) : TgLoc isTg ⊕ DevLoc isTg :=
  if h : isTg l = true then .inl ⟨l, h⟩ else .inr ⟨l, Bool.eq_false_iff.mpr h⟩

/-- Recover the underlying `Loc`. -/
def unsplitLoc (isTg : Loc → Bool) : TgLoc isTg ⊕ DevLoc isTg → Loc
  | .inl b => b.1
  | .inr a => a.1

theorem unsplit_split (isTg : Loc → Bool) (l : Loc) : unsplitLoc isTg (splitLoc isTg l) = l := by
  unfold splitLoc; split <;> rfl

theorem split_unsplit (isTg : Loc → Bool) (x : TgLoc isTg ⊕ DevLoc isTg) :
    splitLoc isTg (unsplitLoc isTg x) = x := by
  cases x with
  | inl b => simp [splitLoc, unsplitLoc, b.2]
  | inr a => simp [splitLoc, unsplitLoc, a.2]

/-- Combine threadgroup and device memory back into `Loc → UInt8`. -/
def remerge (isTg : Loc → Bool) (tm : TgLoc isTg → UInt8) (D : DevLoc isTg → UInt8) (l : Loc) :
    UInt8 :=
  Grid.merge tm D (splitLoc isTg l)

theorem remerge_eq_merge_comp (isTg : Loc → Bool) (tm : TgLoc isTg → UInt8)
    (D : DevLoc isTg → UInt8) (x : TgLoc isTg ⊕ DevLoc isTg) :
    remerge isTg tm D (unsplitLoc isTg x) = Grid.merge tm D x := by
  rw [remerge, split_unsplit]

/-- Lift a `PAct` over `Loc` to `TgLoc isTg ⊕ DevLoc isTg`. -/
def liftAct {σ T C R : Type} (isTg : Loc → Bool) :
    PAct σ Loc UInt8 T C R → PAct σ (TgLoc isTg ⊕ DevLoc isTg) UInt8 T C R
  | .rd a k => .rd (splitLoc isTg a) k
  | .wr a v n => .wr (splitLoc isTg a) v n
  | .coll t c k => .coll t c k
  | .bar t n => .bar t n
  | .halt => .halt

/-- Lift a `Phases.Kernel` over `Loc` to `TgLoc isTg ⊕ DevLoc isTg`. -/
def liftKernel {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat) :
    Kernel σ (TgLoc isTg ⊕ DevLoc isTg) UInt8 Nat T C R Nat :=
  { ids := K.ids, gid := K.gid, step := fun s => liftAct isTg (K.step s), comb := K.comb }

/-- The `Grid.dispatch` model of a `Ctx`: each threadgroup `g < c.groups.size` runs
`liftKernel c.isTg (c.kernelOf M g)` on its own threadgroup memory and shared device memory. -/
def Ctx.gridOf (c : Ctx) (M : Type) [Inhabited M] :=
  Grid.dispatch (fun g => liftKernel c.isTg (c.kernelOf M g)) (List.range c.groups.size)

theorem liftAct_part {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S : Nat → σ) (g : Nat) :
    part (liftKernel isTg K) S g = part K S g := by
  funext j; unfold part liftKernel
  cases h : K.step (S j) <;> simp [h, liftAct, PAct.collC]

theorem liftAct_fire {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S : Nat → σ) (g : Nat) (t : T) :
    fire (liftKernel isTg K) S g t = fire K S g t := by
  funext j; unfold fire; rw [liftAct_part]
  have hcb : contribs (liftKernel isTg K) (part K S g) = contribs K (part K S g) := rfl
  cases h : part K S g j with
  | none => rfl
  | some c0 =>
    simp only [liftKernel]
    cases hs : K.step (S j) <;> simp [liftAct, PAct.collK]
    exact congrArg _ (congrFun (congrArg (K.comb t) hcb) j)

theorem liftAct_fireH {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S : Nat → σ) (H : Nat → List (Ev UInt8 T C Nat)) (g : Nat) (t : T) :
    fireH (liftKernel isTg K) S H g t = fireH K S H g t := by
  funext j; unfold fireH; rw [liftAct_part]

theorem liftAct_barFire {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S : Nat → σ) :
    barFire (liftKernel isTg K) S = barFire K S := by
  funext j; unfold barFire
  by_cases hj : j ∈ K.ids
  · simp only [liftKernel, hj, ↓reduceIte]
    cases h : K.step (S j) <;> simp [liftAct, PAct.barN]
  · simp [liftKernel, hj]

theorem liftKernel_replay {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (i : Nat) (s0 : σ) (m : Loc → UInt8) (h : List (Ev UInt8 T C Nat)) :
    ∀ {s : σ}, (∃ mi, replay K i (s0, m) h = some (s, mi)) ↔
      (∃ mi', replay (liftKernel isTg K) i (s0, fun x => m (unsplitLoc isTg x)) h = some (s, mi')) := by
  induction h with
  | nil =>
    intro s
    simp only [replay, Option.some.injEq, Prod.mk.injEq]
    constructor <;> rintro ⟨_, rfl, _⟩ <;> exact ⟨_, rfl, rfl⟩
  | cons e h ih =>
    intro s
    constructor
    · rintro ⟨mi, h1⟩
      rw [replay_cons] at h1 ⊢
      cases hr : replay K i (s0, m) h with
      | none => rw [hr] at h1; cases h1
      | some p =>
        obtain ⟨s1, m1⟩ := p
        rw [hr] at h1
        obtain ⟨m1', hr'⟩ := (ih (s := s1)).mp ⟨m1, hr⟩
        rw [hr']; dsimp only [Option.bind] at h1 ⊢
        unfold rstep at h1 ⊢
        cases hs : K.step s1 <;> cases e <;> simp [liftKernel, liftAct, hs] at h1 ⊢
        all_goals exact h1.1
    · rintro ⟨mi', h1⟩
      rw [replay_cons] at h1 ⊢
      cases hr : replay (liftKernel isTg K) i (s0, fun x => m (unsplitLoc isTg x)) h with
      | none => rw [hr] at h1; cases h1
      | some p =>
        obtain ⟨s1, m1'⟩ := p
        rw [hr] at h1
        obtain ⟨m1, hr'⟩ := (ih (s := s1)).mpr ⟨m1', hr⟩
        rw [hr']; dsimp only [Option.bind] at h1 ⊢
        unfold rstep at h1 ⊢
        cases hs : K.step s1 <;> cases e <;> simp [liftKernel, liftAct, hs] at h1 ⊢
        all_goals exact h1.1

theorem liftKernel_hreads {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S0 : Nat → σ) (m : Loc → UInt8) (i : Nat) (h : List (Ev UInt8 T C Nat))
    (x : TgLoc isTg ⊕ DevLoc isTg) :
    HReads (liftKernel isTg K) S0 (fun y => m (unsplitLoc isTg y)) i h x ↔
      HReads K S0 m i h (unsplitLoc isTg x) := by
  constructor
  · rintro ⟨q, e, p, s, mi', k, hq, hrp, hst⟩
    obtain ⟨mi, hrp'⟩ := (liftKernel_replay isTg K i (S0 i) m p).mpr ⟨mi', hrp⟩
    simp only [liftKernel] at hst
    cases hs : K.step s with
    | rd a0 k0 =>
      rw [hs] at hst; simp only [liftAct, PAct.rd.injEq] at hst
      obtain ⟨hx, _⟩ := hst
      have ha : unsplitLoc isTg x = a0 := by rw [← hx, unsplit_split]
      rw [ha]; exact ⟨q, e, p, s, mi, k0, hq, hrp', hs⟩
    | wr _ _ _ | coll _ _ _ | bar _ _ | halt => rw [hs] at hst; simp [liftAct] at hst
  · rintro ⟨q, e, p, s, mi, k, hq, hrp, hst⟩
    obtain ⟨mi', hrp'⟩ := (liftKernel_replay isTg K i (S0 i) m p).mp ⟨mi, hrp⟩
    refine ⟨q, e, p, s, mi', k, hq, hrp', ?_⟩
    simp only [liftKernel, hst, liftAct, split_unsplit]

theorem liftKernel_hwrites {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S0 : Nat → σ) (m : Loc → UInt8) (i : Nat) (h : List (Ev UInt8 T C Nat))
    (x : TgLoc isTg ⊕ DevLoc isTg) :
    HWrites (liftKernel isTg K) S0 (fun y => m (unsplitLoc isTg y)) i h x ↔
      HWrites K S0 m i h (unsplitLoc isTg x) := by
  constructor
  · rintro ⟨q, e, p, s, mi', v, n, hq, hrp, hst⟩
    obtain ⟨mi, hrp'⟩ := (liftKernel_replay isTg K i (S0 i) m p).mpr ⟨mi', hrp⟩
    simp only [liftKernel] at hst
    cases hs : K.step s with
    | wr a0 v0 n0 =>
      rw [hs] at hst; simp only [liftAct, PAct.wr.injEq] at hst
      obtain ⟨hx, _, _⟩ := hst
      have ha : unsplitLoc isTg x = a0 := by rw [← hx, unsplit_split]
      rw [ha]; exact ⟨q, e, p, s, mi, v0, n0, hq, hrp', hs⟩
    | rd _ _ | coll _ _ _ | bar _ _ | halt => rw [hs] at hst; simp [liftAct] at hst
  · rintro ⟨q, e, p, s, mi, v, n, hq, hrp, hst⟩
    obtain ⟨mi', hrp'⟩ := (liftKernel_replay isTg K i (S0 i) m p).mp ⟨mi, hrp⟩
    refine ⟨q, e, p, s, mi', v, n, hq, hrp', ?_⟩
    simp only [liftKernel, hst, liftAct, split_unsplit]

theorem liftKernel_xstar {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    {c d : XCfg σ Loc UInt8 T C Nat} (h : XStar K c d) :
    XStar (liftKernel isTg K) ⟨c.S, fun x => c.m (unsplitLoc isTg x), c.H⟩
      ⟨d.S, fun x => d.m (unsplitLoc isTg x), d.H⟩ := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih =>
    cases hs with
    | @rd S m H i a k hi hst =>
      have hst' : (liftKernel isTg K).step (S i) = .rd (splitLoc isTg a) k := by
        simp [liftKernel, hst, liftAct]
      have h1 := XStep.rd (K := liftKernel isTg K) (m := fun x => m (unsplitLoc isTg x)) (H := H) hi hst'
      simp only [unsplit_split] at h1
      exact Star.tail ih h1
    | @wr S m H i a v n hi hst =>
      have hst' : (liftKernel isTg K).step (S i) = .wr (splitLoc isTg a) v n := by
        simp [liftKernel, hst, liftAct]
      have h1 := XStep.wr (K := liftKernel isTg K) (m := fun x => m (unsplitLoc isTg x)) (H := H) hi hst'
      have hupd : upd (fun x => m (unsplitLoc isTg x)) (splitLoc isTg a) v =
          fun x => upd m a v (unsplitLoc isTg x) := by
        funext x; unfold upd
        by_cases hx : x = splitLoc isTg a
        · subst hx; simp [unsplit_split]
        · have hne : unsplitLoc isTg x ≠ a := fun he => hx (by rw [← he, split_unsplit])
          simp [hx, hne]
      rw [hupd] at h1
      exact Star.tail ih h1
    | @coll S m H g t hex hall =>
      have hex' : ∃ j ∈ (liftKernel isTg K).ids, (liftKernel isTg K).gid j = g ∧
          ∃ c0 k, (liftKernel isTg K).step (S j) = .coll t c0 k := by
        obtain ⟨j, hj, hg, c0, k, hst⟩ := hex
        exact ⟨j, hj, hg, c0, k, by simp [liftKernel, hst, liftAct]⟩
      have hall' : ∀ j ∈ (liftKernel isTg K).ids, (liftKernel isTg K).gid j = g →
          (liftKernel isTg K).step (S j) = .halt ∨
            ∃ c0 k, (liftKernel isTg K).step (S j) = .coll t c0 k := by
        intro j hj hg
        rcases hall j hj hg with h1 | ⟨c0, k, h1⟩
        · exact .inl (by simp [liftKernel, h1, liftAct])
        · exact .inr ⟨c0, k, by simp [liftKernel, h1, liftAct]⟩
      have hstep := XStep.coll (K := liftKernel isTg K) (m := fun x => m (unsplitLoc isTg x))
        (H := H) hex' hall'
      rw [liftAct_fire, liftAct_fireH] at hstep
      exact Star.tail ih hstep

theorem liftKernel_run {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (h : Run K S0 m0 fin) :
    Run (liftKernel isTg K) S0 (fun x => m0 (unsplitLoc isTg x))
      (fin.1, fun x => fin.2 (unsplitLoc isTg x)) := by
  induction h with
  | @last S0 m0 c hx hh hrf =>
    refine .last ⟨c.S, fun x => c.m (unsplitLoc isTg x), c.H⟩ (liftKernel_xstar isTg K hx) ?_ ?_
    · intro i hi; simp [liftKernel, hh i hi, liftAct]
    · intro i hi j hj hij x hw
      have hw' := (liftKernel_hwrites isTg K S0 m0 i (c.H i) x).mp hw
      obtain ⟨h1, h2⟩ := hrf i hi j hj hij (unsplitLoc isTg x) hw'
      exact ⟨fun hr => h1 ((liftKernel_hreads isTg K S0 m0 j (c.H j) x).mp hr),
        fun hw2 => h2 ((liftKernel_hwrites isTg K S0 m0 j (c.H j) x).mp hw2)⟩
  | @next S0 m0 fin c t hx hb hrf _ ih =>
    refine .next ⟨c.S, fun x => c.m (unsplitLoc isTg x), c.H⟩ t (liftKernel_xstar isTg K hx) ?_ ?_ ?_
    · intro i hi; obtain ⟨n, hn⟩ := hb i hi; exact ⟨n, by simp [liftKernel, hn, liftAct]⟩
    · intro i hi j hj hij x hw
      have hw' := (liftKernel_hwrites isTg K S0 m0 i (c.H i) x).mp hw
      obtain ⟨h1, h2⟩ := hrf i hi j hj hij (unsplitLoc isTg x) hw'
      exact ⟨fun hr => h1 ((liftKernel_hreads isTg K S0 m0 j (c.H j) x).mp hr),
        fun hw2 => h2 ((liftKernel_hwrites isTg K S0 m0 j (c.H j) x).mp hw2)⟩
    · rw [liftAct_barFire]; exact ih

theorem unlift_pstep {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    {c d : Config σ (TgLoc isTg ⊕ DevLoc isTg) UInt8 Nat}
    (h : Star (PStep (liftKernel isTg K)) c d) :
    Star (PStep K) (c.1, fun l => c.2 (splitLoc isTg l)) (d.1, fun l => d.2 (splitLoc isTg l)) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih =>
    refine Star.tail ih ?_
    cases hs with
    | within hw =>
      apply PStep.within
      cases hw with
      | @rd S m i x k hi hst =>
        simp only [liftKernel] at hst
        cases h0 : K.step (S i) with
        | rd a0 k0 =>
          rw [h0] at hst; simp only [liftAct, PAct.rd.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          exact WStep.rd hi h0
        | wr _ _ _ | coll _ _ _ | bar _ _ | halt => rw [h0] at hst; simp [liftAct] at hst
      | @wr S m i x v n hi hst =>
        simp only [liftKernel] at hst
        cases h0 : K.step (S i) with
        | wr a0 v0 n0 =>
          rw [h0] at hst; simp only [liftAct, PAct.wr.injEq] at hst
          obtain ⟨rfl, rfl, rfl⟩ := hst
          have hupd : (fun l => upd m (splitLoc isTg a0) v0 (splitLoc isTg l)) =
              upd (fun l => m (splitLoc isTg l)) a0 v0 := by
            funext l; unfold upd
            by_cases hl : l = a0
            · subst hl; simp
            · have hne : splitLoc isTg l ≠ splitLoc isTg a0 := fun he => hl (by
                have := congrArg (unsplitLoc isTg) he; simpa [unsplit_split] using this)
              simp [hl, hne]
          rw [hupd]
          exact WStep.wr hi h0
        | rd _ _ | coll _ _ _ | bar _ _ | halt => rw [h0] at hst; simp [liftAct] at hst
      | @coll S m g t hex hall =>
        rw [liftAct_fire]
        apply WStep.coll
        · obtain ⟨j, hj, hg, c0, k, hst⟩ := hex
          simp only [liftKernel] at hst
          cases h0 : K.step (S j) with
          | coll t0 c1 k1 =>
            rw [h0] at hst; simp only [liftAct, PAct.coll.injEq] at hst
            obtain ⟨rfl, rfl, rfl⟩ := hst
            exact ⟨j, hj, hg, c1, k1, h0⟩
          | rd _ _ | wr _ _ _ | bar _ _ | halt => rw [h0] at hst; simp [liftAct] at hst
        · intro j hj hg
          rcases hall j hj hg with h1 | ⟨c0, k, h1⟩
          · simp only [liftKernel] at h1
            cases h0 : K.step (S j) with
            | halt => exact .inl rfl
            | rd _ _ | wr _ _ _ | coll _ _ _ | bar _ _ => rw [h0] at h1; simp [liftAct] at h1
          · simp only [liftKernel] at h1
            cases h0 : K.step (S j) with
            | coll t0 c1 k1 =>
              rw [h0] at h1; simp only [liftAct, PAct.coll.injEq] at h1
              obtain ⟨rfl, rfl, rfl⟩ := h1
              exact .inr ⟨c1, k1, rfl⟩
            | rd _ _ | wr _ _ _ | bar _ _ | halt => rw [h0] at h1; simp [liftAct] at h1
    | @bar S m t hb =>
      rw [liftAct_barFire]
      refine PStep.bar (t := t) fun j hj => ?_
      obtain ⟨n, hn⟩ := hb j hj
      simp only [liftKernel] at hn
      cases h0 : K.step (S j) with
      | bar t0 n0 =>
        rw [h0] at hn; simp only [liftAct, PAct.bar.injEq] at hn
        obtain ⟨rfl, rfl⟩ := hn
        exact ⟨n0, rfl⟩
      | rd _ _ | wr _ _ _ | coll _ _ _ | halt => rw [h0] at hn; simp [liftAct] at hn

theorem lift_pstep {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    {c d : Config σ Loc UInt8 Nat} (h : Star (PStep K) c d) :
    Star (PStep (liftKernel isTg K)) (c.1, fun x => c.2 (unsplitLoc isTg x))
      (d.1, fun x => d.2 (unsplitLoc isTg x)) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih =>
    refine Star.tail ih ?_
    cases hs with
    | within hw =>
      apply PStep.within
      cases hw with
      | @rd S m i a k hi hst =>
        have hst' : (liftKernel isTg K).step (S i) = .rd (splitLoc isTg a) k := by
          simp [liftKernel, hst, liftAct]
        have h1 := WStep.rd (K := liftKernel isTg K) (m := fun x => m (unsplitLoc isTg x)) hi hst'
        simpa [unsplit_split] using h1
      | @wr S m i a v n hi hst =>
        have hst' : (liftKernel isTg K).step (S i) = .wr (splitLoc isTg a) v n := by
          simp [liftKernel, hst, liftAct]
        have h1 := WStep.wr (K := liftKernel isTg K) (m := fun x => m (unsplitLoc isTg x)) hi hst'
        have hupd : upd (fun x => m (unsplitLoc isTg x)) (splitLoc isTg a) v =
            fun x => upd m a v (unsplitLoc isTg x) := by
          funext x; unfold upd
          by_cases hx : x = splitLoc isTg a
          · subst hx; simp [unsplit_split]
          · have hne : unsplitLoc isTg x ≠ a := fun he => hx (by rw [← he, split_unsplit])
            simp [hx, hne]
        rwa [hupd] at h1
      | @coll S m g t hex hall =>
        rw [← liftAct_fire isTg K]
        apply WStep.coll
        · obtain ⟨j, hj, hg, c0, k, hst⟩ := hex
          exact ⟨j, hj, hg, c0, k, by simp [liftKernel, hst, liftAct]⟩
        · intro j hj hg
          rcases hall j hj hg with h1 | ⟨c0, k, h1⟩
          · exact .inl (by simp [liftKernel, h1, liftAct])
          · exact .inr ⟨c0, k, by simp [liftKernel, h1, liftAct]⟩
    | @bar S m t hb =>
      rw [← liftAct_barFire isTg K]
      refine PStep.bar (t := t) fun j hj => ?_
      obtain ⟨n, hn⟩ := hb j hj
      exact ⟨n, by simp [liftKernel, hn, liftAct]⟩

theorem pstep_to_solo {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    {tm0 : TgLoc isTg → UInt8} {D0 : DevLoc isTg → UInt8}
    {S0 : Nat → σ} {d : Config σ Loc UInt8 Nat}
    (h : Star (PStep K) (S0, remerge isTg tm0 D0) d) :
    Star (Solo (Grid.single (liftKernel isTg K)) PUnit.unit) ((S0, tm0), D0)
      ((d.1, fun b => d.2 b.1), fun a => d.2 a.1) := by
  have h1 := lift_pstep isTg K h
  have h0 : (fun x => remerge isTg tm0 D0 (unsplitLoc isTg x)) = Grid.merge tm0 D0 :=
    funext (remerge_eq_merge_comp isTg tm0 D0)
  rw [h0] at h1
  have hgen : ∀ {x y : Config σ (TgLoc isTg ⊕ DevLoc isTg) UInt8 Nat},
      Star (PStep (liftKernel isTg K)) x y →
      Star (Solo (Grid.single (liftKernel isTg K)) PUnit.unit)
        ((x.1, fun b => x.2 (.inl b)), fun a => x.2 (.inr a))
        ((y.1, fun b => y.2 (.inl b)), fun a => y.2 (.inr a)) := by
    intro x y hxy
    induction hxy with
    | refl => exact Star.refl _
    | tail _ hs ih =>
      refine Star.tail ih ?_
      cases hs with
      | within hw =>
        cases hw with
        | @rd S m i loc k hi hst =>
          cases loc with
          | inl b =>
            exact Solo.mk (Gd := Grid.single (liftKernel isTg K)) (k := PUnit.unit)
              (m := fun a => m (.inr a)) (TGMove.rdTg (tm := fun b => m (.inl b)) hi hst)
          | inr a =>
            exact Solo.mk (Gd := Grid.single (liftKernel isTg K)) (k := PUnit.unit)
              (m := fun a => m (.inr a)) (TGMove.rdDev (tm := fun b => m (.inl b)) hi hst)
        | @wr S m i loc v n hi hst =>
          cases loc with
          | inl b =>
            have hstep := Solo.mk (Gd := Grid.single (liftKernel isTg K)) (k := PUnit.unit)
              (m := fun a => m (.inr a)) (TGMove.wrTg (tm := fun b => m (.inl b)) hi hst)
            have htm : upd (fun b' => m (.inl b')) b v = fun b' => upd m (.inl b) v (.inl b') := by
              funext b'; unfold upd; by_cases hbb : b' = b <;> simp [hbb]
            have hdv : (fun a => m (.inr a)) = fun a => upd m (.inl b) v (.inr a) := by
              funext a; simp [upd]
            simpa [GAct.apply, htm, hdv] using hstep
          | inr a =>
            have hstep := Solo.mk (Gd := Grid.single (liftKernel isTg K)) (k := PUnit.unit)
              (m := fun a' => m (.inr a')) (TGMove.wrDev (tm := fun b => m (.inl b)) hi hst)
            have htm : (fun b => m (.inl b)) = fun b => upd m (.inr a) v (.inl b) := by
              funext b; simp [upd]
            have hdv : upd (fun a' => m (.inr a')) a v = fun a' => upd m (.inr a) v (.inr a') := by
              funext a'; unfold upd; by_cases haa : a' = a <;> simp [haa]
            simpa [GAct.apply, htm, hdv] using hstep
        | @coll S m g t hex hall =>
          exact Solo.mk (Gd := Grid.single (liftKernel isTg K)) (k := PUnit.unit)
            (m := fun a => m (.inr a)) (TGMove.coll (tm := fun b => m (.inl b)) hex hall)
      | @bar S m t hb =>
        exact Solo.mk (Gd := Grid.single (liftKernel isTg K)) (k := PUnit.unit)
          (m := fun a => m (.inr a)) (TGMove.bar (tm := fun b => m (.inl b)) hb)
  have h2 := hgen h1
  simpa [Grid.merge, unsplitLoc] using h2

/-- Lift a single-threadgroup `Solo` execution into `Grid.dispatch`. -/
theorem solo_single_to_dispatch {σ T C R : Type} {isTg : Loc → Bool}
    (K : Nat → Kernel σ (TgLoc isTg ⊕ DevLoc isTg) UInt8 Nat T C R Nat)
    (tgs : List Nat) (k : Nat)
    {x y : ((Nat → σ) × (TgLoc isTg → UInt8)) × (DevLoc isTg → UInt8)}
    (h : Star (Solo (Grid.single (K k)) PUnit.unit) x y) :
    Star (Solo (Grid.dispatch K tgs) k) x y := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih => cases hs with | mk hmv => exact Star.tail ih (Solo.mk hmv)

/-- **Grid-level schedule independence from `RunFp` and pairwise disjointness**:
given canonical runs `ms` with footprints `(Rg, Wg)` that are pairwise disjoint on device bytes,
every complete concurrent interleaved execution `Star (Grid.GStep (c.gridOf M))` (from initial
device memory `m0` and arbitrary per-threadgroup initial threadgroup memories `tm0`) ends with
every thread returned and device memory equal to `ms c.groups.size`. -/
theorem grid_det_of_runFp {c : Ctx} (M : Type) [Inhabited M] {m0 : Loc → UInt8}
    {ms : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    (hpos : ∀ g < c.groups.size, 0 < groupSize c.groups[g]!)
    (hms0 : ms 0 = m0)
    (hdisj : ∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a,
      c.isTg a = false → Wg g a → ¬ Rg h a ∧ ¬ Wg h a)
    (tm0 : Nat → TgLoc c.isTg → UInt8)
    (hgr : ∀ g < c.groups.size, ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g)
        (remerge c.isTg (tm0 g) (fun a => ms g a.1)) fin ∧
      ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
    {d : (Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)) × (DevLoc c.isTg → UInt8)}
    (hd : Star (Grid.GStep (c.gridOf M))
      (fun g => (c.start M g, tm0 g), fun a => m0 a.1) d)
    (hdd : ∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (d.1 g)) :
    (∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!, ∃ th', (d.1 g).1 j = ⟨.done th', 0, #[]⟩) ∧
    ∀ a : DevLoc c.isTg, d.2 a = ms c.groups.size a.1 := by
  let D0 : DevLoc c.isTg → UInt8 := fun a => m0 a.1
  let K : Nat → Kernel (MTh CTh M) (TgLoc c.isTg ⊕ DevLoc c.isTg) UInt8 Nat Nat CA Out Nat :=
    fun g => liftKernel c.isTg (c.kernelOf M g)
  let tgs := List.range c.groups.size
  have hstep_unchanged : ∀ g (hg : g < c.groups.size) a, c.isTg a = false → ¬ Wg g a →
      ms (g + 1) a = ms g a := by
    intro g hg a hnt hnw
    obtain ⟨fin, hf2, hrf, -⟩ := hgr g hg
    rw [← hf2 a hnt, runFp_unchanged hrf hnw]
    simp [remerge, splitLoc, hnt, Grid.merge]
  have hprefix : ∀ k ≤ c.groups.size, ∀ a, c.isTg a = false → (∀ h < k, ¬ Wg h a) → ms k a = m0 a := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact congrFun hms0 _
    | succ k ih =>
      intro hk a hnt hnw
      rw [hstep_unchanged k (by omega) a hnt (hnw k (by omega))]
      exact ih (by omega) a hnt (fun h hh => hnw h (by omega))
  have hsolo : ∀ g < c.groups.size, ∃ fin,
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g) (remerge c.isTg (tm0 g) D0) fin ∧
      (∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) := by
    intro g hg
    obtain ⟨fin, _, hrf, hdn⟩ := hgr g hg
    have hag : ∀ a, Rg g a ∨ Wg g a →
        remerge c.isTg (tm0 g) D0 a = remerge c.isTg (tm0 g) (fun a => ms g a.1) a := by
      intro a ha
      unfold remerge splitLoc
      split
      · rfl
      · rename_i hnt
        have hnt' : c.isTg a = false := Bool.eq_false_iff.mpr hnt
        simp only [Grid.merge, D0]
        symm
        apply hprefix g (by omega) a hnt'
        intro h hh hwh
        rcases ha with hr | hw
        · exact (hdisj h g (by omega) hg (by omega) a hnt' hwh).1 hr
        · exact (hdisj h g (by omega) hg (by omega) a hnt' hwh).2 hw
    obtain ⟨m2', hrf', _⟩ := runFp_frame hrf hag
    exact ⟨(fin.1, m2'), hrf', hdn⟩
  have hne : ∀ k ∈ tgs, (K k).ids ≠ [] := by
    intro k hk
    have hk' : k < c.groups.size := List.mem_range.mp hk
    have hp := hpos k hk'
    intro he
    have hlen : (K k).ids.length = 0 := by rw [he]; rfl
    have hids : (K k).ids = List.range (groupSize c.groups[k]!) := rfl
    rw [hids, List.length_range] at hlen
    omega
  have hind : Grid.Indep (c.gridOf M) (fun g => (c.start M g, tm0 g)) D0 := by
    intro i hi j hj hij a hwa
    have hi' : i < c.groups.size := List.mem_range.mp hi
    have hj' : j < c.groups.size := List.mem_range.mp hj
    obtain ⟨fini, hrfi, _⟩ := hsolo i hi'
    obtain ⟨finj, hrfj, _⟩ := hsolo j hj'
    have hWi : Wg i a.1 := by
      obtain ⟨⟨Si, tmi⟩, Di, v, n, hst, hmv⟩ := hwa
      cases hmv with
      | @wrDev _ _ tid _ _ n1 htid hstep =>
        have hp := unlift_pstep c.isTg (c.kernelOf M i) (solo_pstep (K i) (solo_dispatch K tgs i hst))
        have h0 : (fun l => Grid.merge (tm0 i) D0 (splitLoc c.isTg l)) = remerge c.isTg (tm0 i) D0 := rfl
        rw [h0] at hp
        have hne_i : (c.kernelOf M i).ids ≠ [] := by
          have := hne i hi; simpa [K, liftKernel] using this
        have hstep0 : (c.kernelOf M i).step (Si tid) = .wr a.1 v n1 := by
          simp only [liftKernel] at hstep
          cases hs : (c.kernelOf M i).step (Si tid) with
          | wr a0 v0 n0 =>
            rw [hs] at hstep; simp only [liftAct, PAct.wr.injEq] at hstep
            obtain ⟨ha, hv, hn⟩ := hstep
            have ha' : a.1 = a0 := by
              have h1 := congrArg (unsplitLoc c.isTg) ha
              rw [unsplit_split] at h1
              exact h1.symm
            rw [ha', hv, hn]
          | rd _ _ | coll _ _ _ | bar _ _ | halt => rw [hs] at hstep; simp [liftAct] at hstep
        exact (runFp_access_bound hne_i hrfi _ hp tid htid).2 a.1 v n1 hstep0
    obtain ⟨hnr, hnw⟩ := hdisj i j hi' hj' hij a.1 a.2 hWi
    refine ⟨fun hra => hnr ?_, fun hwb => hnw ?_⟩
    · obtain ⟨⟨Sj, tmj⟩, Dj, kk, hst, hmv⟩ := hra
      cases hmv with
      | @rdDev _ _ tid _ kk1 htid hstep =>
        have hp := unlift_pstep c.isTg (c.kernelOf M j) (solo_pstep (K j) (solo_dispatch K tgs j hst))
        have h0 : (fun l => Grid.merge (tm0 j) D0 (splitLoc c.isTg l)) = remerge c.isTg (tm0 j) D0 := rfl
        rw [h0] at hp
        have hne_j : (c.kernelOf M j).ids ≠ [] := by
          have := hne j hj; simpa [K, liftKernel] using this
        have hstep0 : (c.kernelOf M j).step (Sj tid) = .rd a.1 kk1 := by
          simp only [liftKernel] at hstep
          cases hs : (c.kernelOf M j).step (Sj tid) with
          | rd a0 k0 =>
            rw [hs] at hstep; simp only [liftAct, PAct.rd.injEq] at hstep
            obtain ⟨ha, hk⟩ := hstep
            have ha' : a.1 = a0 := by
              have h1 := congrArg (unsplitLoc c.isTg) ha
              rw [unsplit_split] at h1
              exact h1.symm
            rw [ha', hk]
          | wr _ _ _ | coll _ _ _ | bar _ _ | halt => rw [hs] at hstep; simp [liftAct] at hstep
        exact (runFp_access_bound hne_j hrfj _ hp tid htid).1 a.1 kk1 hstep0
    · obtain ⟨⟨Sj, tmj⟩, Dj, v, n, hst, hmv⟩ := hwb
      cases hmv with
      | @wrDev _ _ tid _ _ n1 htid hstep =>
        have hp := unlift_pstep c.isTg (c.kernelOf M j) (solo_pstep (K j) (solo_dispatch K tgs j hst))
        have h0 : (fun l => Grid.merge (tm0 j) D0 (splitLoc c.isTg l)) = remerge c.isTg (tm0 j) D0 := rfl
        rw [h0] at hp
        have hne_j : (c.kernelOf M j).ids ≠ [] := by
          have := hne j hj; simpa [K, liftKernel] using this
        have hstep0 : (c.kernelOf M j).step (Sj tid) = .wr a.1 v n1 := by
          simp only [liftKernel] at hstep
          cases hs : (c.kernelOf M j).step (Sj tid) with
          | wr a0 v0 n0 =>
            rw [hs] at hstep; simp only [liftAct, PAct.wr.injEq] at hstep
            obtain ⟨ha, hv, hn⟩ := hstep
            have ha' : a.1 = a0 := by
              have h1 := congrArg (unsplitLoc c.isTg) ha
              rw [unsplit_split] at h1
              exact h1.symm
            rw [ha', hv, hn]
          | rd _ _ | coll _ _ _ | bar _ _ | halt => rw [hs] at hstep; simp [liftAct] at hstep
        exact (runFp_access_bound hne_j hrfj _ hp tid htid).2 a.1 v n1 hstep0
  have hseq_aux : ∀ k ≤ c.groups.size, ∀ (S : Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)),
      (∀ g, k ≤ g → g < c.groups.size → S g = (c.start M g, tm0 g)) →
      ∃ fin, SeqRun (c.gridOf M) ((List.range c.groups.size).drop k) (S, fun a => ms k a.1) fin ∧
        fin.2 = (fun a => ms c.groups.size a.1) ∧
        ∀ g, k ≤ g → g < c.groups.size → ∀ j < groupSize c.groups[g]!,
          ∃ th', (fin.1 g).1 j = ⟨.done th', 0, #[]⟩ := by
    intro k
    have hrem : ∀ n k, k + n = c.groups.size →
        ∀ (S : Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)),
        (∀ g, k ≤ g → g < c.groups.size → S g = (c.start M g, tm0 g)) →
        ∃ fin, SeqRun (c.gridOf M) ((List.range c.groups.size).drop k) (S, fun a => ms k a.1) fin ∧
          fin.2 = (fun a => ms c.groups.size a.1) ∧
          ∀ g, k ≤ g → g < c.groups.size → ∀ j < groupSize c.groups[g]!,
            ∃ th', (fin.1 g).1 j = ⟨.done th', 0, #[]⟩ := by
      intro n
      induction n with
      | zero =>
        intro k hk S _
        have hke : k = c.groups.size := by omega
        subst hke
        rw [List.drop_eq_nil_of_le (by simp)]
        exact ⟨(S, fun a => ms c.groups.size a.1), .nil _, rfl, fun g h1 h2 => by omega⟩
      | succ n ih =>
        intro k hk S hS
        have hdrop : (List.range c.groups.size).drop k = k :: (List.range c.groups.size).drop (k + 1) := by
          have hklt : k < (List.range c.groups.size).length := by simp; omega
          rw [List.drop_eq_getElem_cons hklt]
          simp
        rw [hdrop]
        obtain ⟨fink, hf2k, hrfk, hdnk⟩ := hgr k (by omega)
        have hpstep : Star (PStep (c.kernelOf M k))
            (c.start M k, remerge c.isTg (tm0 k) (fun a => ms k a.1)) fink :=
          run_to_pstep hrfk.run
        have hsolo_k : Star (Solo (c.gridOf M) k) (S k, fun a => ms k a.1)
            ((fink.1, fun b => fink.2 b.1), fun a => ms (k + 1) a.1) := by
          rw [hS k (Nat.le_refl _) (by omega)]
          have h1 := solo_single_to_dispatch K tgs k (pstep_to_solo c.isTg (c.kernelOf M k) hpstep)
          have hdv : (fun a : DevLoc c.isTg => fink.2 a.1) = fun a => ms (k + 1) a.1 :=
            funext fun a => hf2k a.1 a.2
          rwa [hdv] at h1
        have hdone_k : TGDone (K k) (fink.1, fun b => fink.2 b.1) := by
          intro j hj
          have hj' : j < groupSize c.groups[k]! := List.mem_range.mp hj
          obtain ⟨th', hth'⟩ := hdnk j hj'
          have hst : (c.kernelOf M k).step (fink.1 j) = .halt := by rw [hth']; rfl
          simp [K, liftKernel, hst, liftAct]
        let S' := upd S k (fink.1, fun b => fink.2 b.1)
        obtain ⟨fin, hsr, hf2, hdn⟩ := ih (k + 1) (by omega) S' (fun g h1 h2 => by
          simp only [S', upd, show g ≠ k by omega, ↓reduceIte]
          exact hS g (by omega) h2)
        refine ⟨fin, SeqRun.cons hsolo_k hdone_k hsr, hf2, fun g h1 h2 => ?_⟩
        by_cases hgk : g = k
        · subst hgk
          have hnot : g ∉ (List.range c.groups.size).drop (g + 1) := by
            intro hm
            obtain ⟨i, hi, he⟩ := List.mem_drop_iff_getElem.mp hm
            simp at he; omega
          have hkeepS : ∀ {ks : List Nat} {x y : (Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)) × (DevLoc c.isTg → UInt8)},
              SeqRun (c.gridOf M) ks x y → g ∉ ks → y.1 g = x.1 g := by
            intro ks x y hq hnk
            induction hq with
            | nil => rfl
            | @cons g0 gs0 S0 m0 s0 m0' c0 _ _ _ ih0 =>
              have hne0 : g ≠ g0 := fun he => hnk (he ▸ List.mem_cons_self)
              rw [ih0 (fun h => hnk (List.mem_cons_of_mem _ h))]
              exact upd_other S0 s0 hne0
          rw [hkeepS hsr hnot]
          simp only [S', upd_same]
          exact hdnk
        · exact hdn g (by omega) h2
    intro hle S hS
    exact hrem (c.groups.size - k) k (by omega) S hS
  obtain ⟨finSeq, hseq, hf2Seq, hdnSeq⟩ := hseq_aux 0 (Nat.zero_le _)
    (fun g => (c.start M g, tm0 g)) (fun _ _ _ => rfl)
  simp only [List.drop_zero, hms0] at hseq
  have hdet : Grid.Det (c.gridOf M) (fun g => (c.start M g, tm0 g)) D0 := by
    intro g hg c1 c2 h1 hd1 h2 hd2
    have hg' := List.mem_range.mp hg
    obtain ⟨fing, hrfg, _⟩ := hsolo g hg'
    have hr := liftKernel_run c.isTg (c.kernelOf M g) hrfg.run
    have h0 : (fun x => remerge c.isTg (tm0 g) D0 (unsplitLoc c.isTg x)) = Grid.merge (tm0 g) D0 :=
      funext (remerge_eq_merge_comp c.isTg (tm0 g) D0)
    rw [h0] at hr
    exact tg_det (K g) (hne g hg) hr (solo_dispatch K tgs g h1) hd1 (solo_dispatch K tgs g h2) hd2
  have hgrid_eq := Grid.grid_seq_det (c.gridOf M) (fun g => (c.start M g, tm0 g)) D0
    hind hdet (order := tgs) (fun _ h => h) (fun _ h => h) List.nodup_range hseq hd
    (fun g hg => hdd g (List.mem_range.mp hg))
  refine ⟨fun g hg => ?_, fun a => ?_⟩
  · rw [hgrid_eq.1 g (List.mem_range.mpr hg)]
    exact hdnSeq g (Nat.zero_le _) hg
  · rw [hgrid_eq.2, hf2Seq]

end AIRLean.Prove
