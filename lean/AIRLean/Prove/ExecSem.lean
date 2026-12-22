import AIRLean.Prove.ExecSemCore
import AIRLean.Prove.ExecSemOps
import AIRLean.Prove.ExecSemExt

/-!
# Prove mode's symbolic step simulates the evaluator's

Top-level step simulation (`step_wp`, `step_sim`) plus control-flow, vector/aggregate element, and
collective-synchronisation step lemmas. Core definitions and codec lemmas live in
`Prove/ExecSemCore.lean`, scalar/vector ops and memory/call lemmas in `Prove/ExecSemOps.lean`, and
external intrinsic / `simdgroup_matrix` lemmas in `Prove/ExecSemExt.lean`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

section Sim
variable {c : Code} {p : Eval.Prog}
  (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
  (e : SEnv) (pm : Concrete.Priv)

theorem tho_jump {V : Nat → PBV} {pm : Concrete.Priv} {s : STh} {ss' : Array SV} {regs : Array Val}
    {steps : Nat} (hsteps : steps ≤ s.steps) {allocs : List Val} {stack : List Frame}
    (haux : ThAux V s allocs stack pm) (pc : Nat) (h : RegsOK V ss' regs) (ctx : ThreadCtx)
    (n : UInt8) (pend : Nat) :
    ThOK V { s with pc, regs := ss', steps := s.steps + 1 }
      ⟨ctx, s.fn, pc, regs, allocs, s.rdst, stack, s.depth, steps + 1, n, pend⟩ pm :=
  ⟨rfl, rfl, h, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩

include hc in
theorem sim_br {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ed : Edge} {dst line : Nat}
    {note : UInt8} (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.br ed, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_bind (wp_movesS e hr ed.moves fun ss' h' => wp_pure (wp_pure fun g => ?_)))
  unfold Eval.step
  simp only [hci]
  exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩

theorem imm_bit {V : Nat → PBV} (b : Nat) : (u64 ((Arg.imm b).val V 1) &&& 1 != 0) = decide (b % 2 = 1) := by
  rw [Symb.SymEval.u64_bit, lsb_imm]

include hc in
theorem sim_condbr {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd : Opnd} {te fe : Edge}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.condbr cnd te fe, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  have hcv' : ∀ x, sc = .int 1 x → fetch regs cnd = .int 1 (u64 (x.val e.V 1)) := by
    intro x hx; subst hx; exact hcv
  split
  · rename_i b
    have hcb := hcv' _ rfl
    refine wp_bind (wp_bind (wp_movesS e hr _ fun ss' h' => wp_pure (wp_pure fun g => ?_)))
    unfold Eval.step
    simp only [hci, hcb, imm_bit]
    by_cases hb : b % 2 = 1
    · simp only [hb, decide_true, ite_true] at h' ⊢
      exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩
    · simp only [hb, decide_false, ite_false] at h' ⊢
      exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩
  · rename_i x _
    have hcb := hcv' _ rfl
    refine wp_bind (wp_bind (wp_movesS e hr _ fun st ht' => wp_pure (wp_bind (wp_bind
      (wp_movesS e hr _ fun sf hf => wp_pure (wp_pure fun g => ?_))))))
    unfold Eval.step
    simp only [hci, hcb, Symb.SymEval.u64_bit]
    simp only [StepSim]
    cases (x.val e.V 1).getLsbD 0
    · exact ⟨_, rfl, tho_jump hsteps haux _ hf _ _ _⟩
    · exact ⟨_, rfl, tho_jump hsteps haux _ ht' _ _ _⟩
  · exact wp_unsup

private def SwitchCasesOK (V : Nat → PBV) (s : STh) (regs : Array Val) (x : Arg) (w : Nat) :
    List (UInt64 × Edge) → List (Arg × STh) → Prop
  | [], [] => True
  | (v, ed) :: cs, (cnd, th) :: scs =>
      (holds V cnd ↔ v = u64 (x.val V w)) ∧
      th.fn = s.fn ∧ th.pc = ed.pc ∧ RegsOK V th.regs (applyMoves regs ed.moves) ∧
      th.allocs = s.allocs ∧ th.rdst = s.rdst ∧ th.stack = s.stack ∧
      th.depth = s.depth ∧ th.steps = s.steps + 1 ∧ th.priv = s.priv ∧
      SwitchCasesOK V s regs x w cs scs
  | _, _ => False

private theorem switchTarget_ok {V : Nat → PBV} {s : STh} {regs : Array Val} {x : Arg} {w : Nat}
    {dflt : Edge} {dfltTh : STh}
    {steps : Nat} (hsteps : steps ≤ s.steps) {allocs : List Val} {stack : List Frame}
    {pm : Concrete.Priv} (haux : ThAux V s allocs stack pm) (ctx : ThreadCtx) (n : UInt8) (pend : Nat)
    (hdflt : ThOK V dfltTh ⟨ctx, s.fn, dflt.pc, applyMoves regs dflt.moves, allocs, s.rdst, stack,
      s.depth, steps + 1, n, pend⟩ pm) :
    ∀ {cs : List (UInt64 × Edge)} {scs : List (Arg × STh)},
    SwitchCasesOK V s regs x w cs scs →
    ThOK V (switchTarget V scs dfltTh)
      ⟨ctx, s.fn, ((cs.find? (·.1 == u64 (x.val V w))).elim dflt (·.2)).pc,
        applyMoves regs ((cs.find? (·.1 == u64 (x.val V w))).elim dflt (·.2)).moves,
        allocs, s.rdst, stack, s.depth, steps + 1, n, pend⟩ pm
  | [], [], _ => hdflt
  | (v, ed) :: cs, (cnd, th) :: scs, ⟨hiff, hfn, hpc, hrg, hall, hrd, hst, hdp, hstp, hpr, hrest⟩ => by
    simp only [switchTarget, List.find?_cons]
    by_cases hv : v = u64 (x.val V w)
    · have hc : (cnd.val V 1).getLsbD 0 = true := hiff.mpr hv
      simp only [hc, ↓reduceIte, hv, beq_self_eq_true, Option.elim_some]
      exact ⟨hfn.symm, hpc.symm, hrg, hall ▸ haux.allocs, hrd.symm, hst ▸ haux.stack,
        hdp.symm, by simp only [hstp]; omega, hpr ▸ haux.priv⟩
    · have hc : (cnd.val V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => hv (hiff.mp h)
      have hbf : (v == u64 (x.val V w)) = false := beq_false_of_ne hv
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hbf]
      exact switchTarget_ok hsteps haux ctx n pend hdflt hrest
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

private theorem wp_switchCases (e : SEnv) {s : STh} {regs : Array Val} (hr : RegsOK e.V s.regs regs)
    {x : Arg} {w : Nat} (hw : w ≤ 64) :
    ∀ (cs : List (UInt64 × Edge)) {ss : SS} {Q : List (Arg × STh) → SS → Prop},
    (∀ scs ss', SLe ss ss' → (Good e ss' → SwitchCasesOK e.V s regs x w cs scs) → Q scs ss') →
    Wp (cs.mapM fun (v, ed) => do
      let cond ← if v.toNat < 2 ^ w then eqN w x (.imm v.toNat) else pure (.imm 0)
      pure (cond, ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh))) ss Q := by
  intro cs
  induction cs with
  | nil => intro ss Q k; exact wp_pure (k [] ss (SLe.refl ss) fun _ => trivial)
  | cons ve cs ih =>
    obtain ⟨v, ed⟩ := ve
    intro ss Q k
    simp only [List.mapM_cons]
    have hstep : ∀ (cond : Arg) (s1 : SS), SLe ss s1 →
        (Good e s1 → (holds e.V cond ↔ v = u64 (x.val e.V w))) →
        Wp (do
            let th ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh)
            pure (cond, th)) s1
          (fun a s1' => Wp (do
            let xs ← cs.mapM fun (v, ed) => do
              let cond ← if v.toNat < 2 ^ w then eqN w x (.imm v.toNat) else pure (.imm 0)
              pure (cond, ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh))
            pure (a :: xs)) s1' Q) := by
      intro cond s1 h1 hc1
      refine wp_bind (wp_bind (wp_movesS e hr ed.moves fun ss' h' => wp_pure (wp_pure ?_)))
      refine wp_bind (ih fun scs s2 h2 hscs => wp_pure (k ((cond, { s with pc := ed.pc, regs := ss', steps := s.steps + 1 }) :: scs)
        s2 (h1.trans h2) fun g =>
          ⟨hc1 (g.mono h2), rfl, rfl, h', rfl, rfl, rfl, rfl, rfl, rfl, hscs g⟩))
    refine wp_bind ?_
    by_cases hv : v.toNat < 2 ^ w
    · simp only [hv, ↓reduceIte]
      refine wp_bind (wp_eqN e fun cond s1 h1 v1 => hstep cond s1 h1 fun g => ?_)
      rw [v1 g]
      have hxlt : (x.val e.V w).toNat < 2 ^ w := BitVec.isLt _
      have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
      constructor
      · intro heq
        apply UInt64.toNat_inj.mp
        have h1 := congrArg BitVec.toNat heq
        simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h1
        simp only [Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (x.val e.V w).toNat < 2 ^ 64)]
        exact h1.symm
      · intro heq
        apply BitVec.eq_of_toNat_eq
        have h1 := congrArg UInt64.toNat heq
        simp only [Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (x.val e.V w).toNat < 2 ^ 64)] at h1
        simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
        exact h1.symm
    · simp only [hv, ↓reduceIte]
      refine wp_bind (wp_pure (hstep (.imm 0) ss (SLe.refl ss) fun _ => ?_))
      have hxlt : (x.val e.V w).toNat < 2 ^ w := BitVec.isLt _
      have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
      have hne : v ≠ u64 (x.val e.V w) := by
        intro heq
        have h1 := congrArg UInt64.toNat heq
        simp only [Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (x.val e.V w).toNat < 2 ^ 64)] at h1
        omega
      exact ⟨fun h => by simp [holds, Arg.val] at h, fun h => absurd h hne⟩

private theorem array_find?_eq_toList {α : Type} (a : Array α) (f : α → Bool) :
    a.find? f = a.toList.find? f :=
  Array.find?_toList.symm

include hc in
theorem sim_switch {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd : Opnd} {dflt : Edge}
    {cs : Array (UInt64 × Edge)} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.switch cnd dflt cs, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  split
  · rename_i w b
    have hcb : fetch regs cnd = _ := hcv
    refine wp_if_unsup fun hb => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hb, hw⟩ := hb
    refine wp_bind (wp_bind (wp_movesS e hr _ fun ss' h' => wp_pure (wp_pure fun g => ?_)))
    have hB : (u64 ((Arg.imm b).val e.V w)).toNat = b := by
      have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
      simp only [Arg.val, Int.u64, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
    have hf : (fun x : UInt64 × Edge => x.1 == u64 ((Arg.imm b).val e.V w)) =
        (fun x => x.1.toNat == b) := by
      funext x
      by_cases h : x.1 = u64 ((Arg.imm b).val e.V w)
      · rw [h, hB]; simp
      · have h' : x.1.toNat ≠ b := fun h' => h (UInt64.toNat_inj.mp (h'.trans hB.symm))
        rw [show (x.1 == u64 ((Arg.imm b).val e.V w)) = false from beq_false_of_ne h,
          show (x.1.toNat == b) = false by simp [h']]
    unfold Eval.step
    simp only [hci, hcb, hf]
    exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩
  · rename_i w x _
    have hcb : fetch regs cnd = _ := hcv
    refine wp_if_unsup fun hw => ?_
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine wp_bind (wp_switchCases e hr hw.2 cs.toList fun scs s1 h1 hscs =>
      wp_bind (wp_bind (wp_movesS e hr dflt.moves fun dss' hd' => wp_pure (wp_pure fun g => ?_))))
    unfold Eval.step
    simp only [hci, hcb, StepSim, List.toList_toArray, array_find?_eq_toList]
    exact ⟨_, rfl, switchTarget_ok hsteps haux ctx notes pend
      (tho_jump hsteps haux dflt.pc hd' ctx notes pend) (hscs g)⟩
  · exact wp_unsup

include hc in
theorem sim_ret {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v : Option Opnd}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ret v, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  have hpr' := priv_free_fold_ok c.L c.ftz haux.allocs haux.priv
  have hret : ∀ (rv : Option SV) (huns : (v.map (fetch regs)).any isUnset = false)
      (hrv : match rv, v.map (fetch regs) with
        | none, none => True
        | some x, some y => SVOK e.V x y
        | _, _ => False),
      StepSim e.V c pm
        (match s.stack with
          | [] => .done
          | ⟨cf, cpc, cregs, calloc, cdst⟩ :: rest =>
            let cregs' := match rv with
              | some x => cregs.setIfInBounds s.rdst x
              | none => cregs
            .next ⟨cf, cpc, cregs', calloc, cdst, rest, s.depth - 1, s.steps + 1,
              s.allocs.foldl (fun sp al => sp.setLive al false) s.priv, s.lane⟩)
        (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
          ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm ()) := by
    intro rv huns hrv
    unfold Eval.step
    simp only [hci, huns, Bool.false_eq_true, ite_false]
    have hstk := haux.stack
    cases hs : s.stack with
    | nil =>
      rw [hs] at hstk
      cases stack with
      | nil => exact ⟨_, _, _, rfl⟩
      | cons => exact hstk.elim
    | cons sf srest =>
      obtain ⟨cf, cpc, cregs, calloc, cdst⟩ := sf
      rw [hs] at hstk
      cases stack with
      | nil => exact hstk.elim
      | cons f frest =>
        obtain ⟨cf', cpc', cregs', calloc', cdst'⟩ := f
        obtain ⟨⟨hfn, hpc, hrg, hall, hrd⟩, hrest⟩ := hstk
        simp only at hfn hpc hrg hall hrd
        subst hfn hpc hrd
        cases v with
        | none =>
          cases rv with
          | none =>
            exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hrg, hall, rfl, hrest, rfl, by simp only; omega, hpr'⟩⟩
          | some _ => exact hrv.elim
        | some o =>
          cases rv with
          | none => exact hrv.elim
          | some x =>
            exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hrg.set hrv s.rdst, hall, rfl, hrest, rfl,
              by simp only; omega, hpr'⟩⟩
  cases v with
  | none =>
    refine wp_bind (wp_pure ?_)
    cases hs : s.stack with
    | nil => exact wp_pure fun _ => by simpa [hs] using hret none rfl trivial
    | cons sf srest => exact wp_pure fun _ => by simpa [hs] using hret none rfl trivial
  | some o =>
    refine wp_bind (wp_bind (wp_fetch e hr o fun sv hu hv => wp_pure ?_))
    obtain ⟨hu', -⟩ := svok_clean hv hu
    cases hs : s.stack with
    | nil => exact wp_pure fun _ => by simpa [hs] using hret (some sv) (by simp [hu']) hv
    | cons sf srest => exact wp_pure fun _ => by simpa [hs] using hret (some sv) (by simp [hu']) hv

omit hc in
theorem sim_fault {s : STh} {t : Thread} {f : Fault}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fault f, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  unfold step
  simp only [hins]
  split
  · exact wp_unsup
  · exact wp_pure fun _ => trivial

private theorem iteSV_sle (e : SEnv) (c : Arg) :
    ∀ (sa sb : SV) {s : SS}, Wp (iteSV c sa sb) s (fun _ s' => SLe s s')
  | .int w y, .int w' z, s => by
    unfold iteSV
    refine wp_if_unsup fun _ => wp_bind (wp_ite e fun _ _ h1 _ => wp_pure h1)
  | .flt kf y, .flt kf' z, s => by
    unfold iteSV
    refine wp_if_unsup fun _ => wp_bind (wp_ite e fun _ _ h1 _ => wp_pure h1)
  | .ptr as al y, .ptr as' al' z, s => by
    unfold iteSV
    split
    · exact wp_bind (wp_ite e fun _ _ h1 _ => wp_pure h1)
    · split
      · exact wp_pure (SLe.refl s)
      · exact wp_unsup
  | .vec xs, .vec ys, s => by
    unfold iteSV
    refine wp_if_unsup fun _ => ?_
    have hlist : ∀ (l1 l2 : List SV) (_ : sizeOf l1 ≤ sizeOf xs) {s0 : SS} {Q0 : List SV → SS → Prop},
        (∀ rs s1, SLe s0 s1 → Q0 rs s1) →
        Wp (iteSV.iteSVList c l1 l2) s0 Q0 := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 _ s0 Q0 k0
        cases l2 with
        | nil => exact wp_pure (k0 [] s0 (SLe.refl s0))
        | cons _ _ => exact wp_unsup
      | cons a l1 ih =>
        intro l2 hle s0 Q0 k0
        cases l2 with
        | nil => exact wp_unsup
        | cons b l2 =>
          simp only [iteSV.iteSVList]
          exact wp_bind (wp_mono (iteSV_sle e c a b) fun x s1 hs1 _ =>
            wp_bind (ih l2 (by simp at hle ⊢; omega) fun xs' s2 hs2 => wp_pure (k0 (x :: xs') s2 (hs1.trans hs2))))
    exact wp_bind (hlist xs ys (Nat.le_refl _) fun _ s1 h1 => wp_pure h1)
  | .agg xs, .agg ys, s => by
    unfold iteSV
    refine wp_if_unsup fun _ => ?_
    have hlist : ∀ (l1 l2 : List SV) (_ : sizeOf l1 ≤ sizeOf xs) {s0 : SS} {Q0 : List SV → SS → Prop},
        (∀ rs s1, SLe s0 s1 → Q0 rs s1) →
        Wp (iteSV.iteSVList c l1 l2) s0 Q0 := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 _ s0 Q0 k0
        cases l2 with
        | nil => exact wp_pure (k0 [] s0 (SLe.refl s0))
        | cons _ _ => exact wp_unsup
      | cons a l1 ih =>
        intro l2 hle s0 Q0 k0
        cases l2 with
        | nil => exact wp_unsup
        | cons b l2 =>
          simp only [iteSV.iteSVList]
          exact wp_bind (wp_mono (iteSV_sle e c a b) fun x s1 hs1 _ =>
            wp_bind (ih l2 (by simp at hle ⊢; omega) fun xs' s2 hs2 => wp_pure (k0 (x :: xs') s2 (hs1.trans hs2))))
    exact wp_bind (hlist xs ys (Nat.le_refl _) fun _ s1 h1 => wp_pure h1)
  | .int _ _, .flt _ _, _ | .int _ _, .ptr _ _ _, _ | .int _ _, .vec _, _ | .int _ _, .agg _, _ | .int _ _, .unset, _
  | .flt _ _, .int _ _, _ | .flt _ _, .ptr _ _ _, _ | .flt _ _, .vec _, _ | .flt _ _, .agg _, _ | .flt _ _, .unset, _
  | .ptr _ _ _, .int _ _, _ | .ptr _ _ _, .flt _ _, _ | .ptr _ _ _, .vec _, _ | .ptr _ _ _, .agg _, _ | .ptr _ _ _, .unset, _
  | .vec _, .int _ _, _ | .vec _, .flt _ _, _ | .vec _, .ptr _ _ _, _ | .vec _, .agg _, _ | .vec _, .unset, _
  | .agg _, .int _ _, _ | .agg _, .flt _ _, _ | .agg _, .ptr _ _ _, _ | .agg _, .vec _, _ | .agg _, .unset, _
  | .unset, _, _ => by unfold iteSV; exact wp_unsup
termination_by sa _ => sizeOf sa
decreasing_by
  all_goals simp at hle ⊢; omega

private theorem wp_iteSV_g (c : Arg) (sa sb : SV) {va vb : Val} {s : SS} {Q : SV → SS → Prop}
    (ha : Good e s → SVOK e.V sa va) (hb : Good e s → SVOK e.V sb vb)
    (k : ∀ r s', SLe s s' → (Good e s' → SVOK e.V r (bif (c.val e.V 1).getLsbD 0 then va else vb)) → Q r s') :
    Wp (iteSV c sa sb) s Q := by
  by_cases hg : Good e s
  · exact wp_iteSV e c sa sb (ha hg) (hb hg) k
  · intro r s' hrun
    have hle : SLe s s' := (iteSV_sle e c sa sb r s' hrun).1
    exact ⟨hle, k r s' hle fun g' => absurd (g'.mono hle) hg⟩

private theorem u64_toNat_val {V : Nat → PBV} {w : Nat} (hw : w ≤ 64) (a : Arg) :
    (u64 (a.val V w)).toNat = (a.val V w).toNat := by
  have hlt : (a.val V w).toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hw)
  simp [Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

include hc in
theorem sim_extractelement {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v idx : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.extractelement v idx pz, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr v fun sv hvv => ?_)
  refine wp_bind (wp_fetch e hr idx fun si hui hiv => ?_)
  match sv, si with
  | .vec es, .int w ia =>
    cases hcv : fetch regs v with
    | vec ces =>
      rw [hcv] at hvv
      have hces_len : es.length = ces.size := by simpa using hvv.length
      have hci' : fetch regs idx = .int w (u64 (ia.val e.V w)) := hiv
      refine wp_if_unsup fun hok => ?_
      simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
      obtain ⟨⟨h0, hw⟩, hpos⟩ := hok
      have hidx_nat : Eval.indexOf (.int w (u64 (ia.val e.V w))) = some (ia.val e.V w).toNat := by
        simp [Eval.indexOf, u64_toNat_val hw]
      have hud : hasUndef (.int w (u64 (ia.val e.V w))) = false := rfl
      cases hia : ia with
      | imm k =>
        rw [hia] at hci' hidx_nat hud
        by_cases hk : k < es.length ∧ k < 2 ^ w
        · simp only [hk.1, hk.2, decide_true, Bool.and_self, ↓reduceIte]
          refine wp_pure fun _ => ?_
          have hval : ((Arg.imm k).val e.V w).toNat = k := by
            simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk.2]
          unfold Eval.step
          simp only [hci, hcv, hci', hidx_nat, hval, hud]
          have hget : ces.getD k pz = ces[k]'(by omega) := by
            simp [Array.getD, show k < ces.size by omega]
          rw [hget]
          have hok_k : SVOK e.V es[k]! (ces[k]'(by omega)) := by
            rw [getElem!_pos es k hk.1]
            have h1 := SVsOK.getElem hvv k hk.1 (by simp [hces_len]; omega)
            simpa using h1
          exact sim_put hr hsteps haux hok_k _ _ _ _ _
        · have hkf : (decide (k < es.length) && decide (k < 2 ^ w)) = false := by
            by_cases h1 : k < es.length
            · by_cases h2 : k < 2 ^ w
              · exact absurd ⟨h1, h2⟩ hk
              · simp [h1, h2]
            · simp [h1]
          simp only [hkf, Bool.false_eq_true, ↓reduceIte]
          refine wp_bind (wp_oblige e fun s1 h1 ho1 => wp_pure fun g => ?_)
          have hbot := ho1 g; simp [holds, Arg.val] at hbot
      | node id =>
        simp only []
        rw [← hia]
        refine wp_bind (wp_discard (wp_defined fun _ => ?_))
        let n := min es.length (2 ^ w)
        have hn_pos : 0 < n := Nat.lt_min.mpr ⟨hpos, Nat.two_pow_pos w⟩
        have hn_es : n ≤ es.length := Nat.min_le_left _ _
        have hn_pow : n ≤ 2 ^ w := Nat.min_le_right _ _
        have hfold_aux : ∀ (m : Nat) (hm : m ≤ n - 1) (acc : SV) {s0 : SS} {Q0 : SV → SS → Prop},
            (Good e s0 → (ia.val e.V w).toNat < n ∧
              SVOK e.V acc ces[n - 1]!) →
            (∀ r s', SLe s0 s' → (Good e s' →
              SVOK e.V r (if n - 1 - m ≤ (ia.val e.V w).toNat then ces[(ia.val e.V w).toNat]! else ces[n - 1]!)) → Q0 r s') →
            Wp ((List.range m).foldlM (fun acc j => do
              let k := n - 2 - j
              iteSV (← eqN w ia (.imm k)) es[k]! acc) acc) s0 Q0 := by
          intro m
          induction m with
          | zero =>
            intro hm acc s0 Q0 hacc k0
            simp only [List.range_zero, List.foldlM_nil]
            refine wp_pure (k0 acc s0 (SLe.refl s0) fun g => ?_)
            obtain ⟨hlt, hok0⟩ := hacc g
            by_cases hge : n - 1 - 0 ≤ (ia.val e.V w).toNat
            · have heq : (ia.val e.V w).toNat = n - 1 := by omega
              simp only [hge, ↓reduceIte]; rw [heq]; exact hok0
            · simp only [hge, ↓reduceIte]; exact hok0
          | succ m ih =>
            intro hm acc s0 Q0 hacc k0
            rw [List.range_succ, List.foldlM_append]
            refine wp_bind (ih (by omega) acc hacc fun r1 s1 h1 hr1 => ?_)
            simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
            let kv := n - 2 - m
            have hkv_lt : kv < es.length := by omega
            have hkv_pow : kv < 2 ^ w := by omega
            have hkv_ok : SVOK e.V es[kv]! ces[kv]! := by
              rw [getElem!_pos es kv hkv_lt, getElem!_pos ces kv (by omega)]
              have h1' := SVsOK.getElem hvv kv hkv_lt (by simp [hces_len]; omega)
              simpa using h1'
            refine wp_bind (wp_eqN e fun eqc s2 h2 veq => ?_)
            refine wp_iteSV_g e eqc es[kv]! r1
              (va := ces[kv]!)
              (vb := if n - 1 - m ≤ (ia.val e.V w).toNat then ces[(ia.val e.V w).toNat]! else ces[n - 1]!)
              (fun _ => hkv_ok) (fun g2 => hr1 (g2.mono h2)) fun r2 s3 h3 hr2 =>
              k0 r2 s3 (h1.trans (h2.trans h3)) fun g => ?_
            have hr2' := hr2 g
            have veq' := veq (g.mono h3)
            unfold holds at veq'
            have himm : ((Arg.imm kv).val e.V w).toNat = kv := by
              simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkv_pow]
            have heq_iff : (eqc.val e.V 1).getLsbD 0 = true ↔ (ia.val e.V w).toNat = kv := by
              rw [veq']
              constructor
              · intro he
                have := congrArg BitVec.toNat he
                rwa [himm] at this
              · intro he
                apply BitVec.eq_of_toNat_eq
                rw [himm, he]
            by_cases hkeq : (ia.val e.V w).toNat = kv
            · have hct : (eqc.val e.V 1).getLsbD 0 = true := heq_iff.mpr hkeq
              have hge : n - 1 - (m + 1) ≤ (ia.val e.V w).toNat := by omega
              rw [hct] at hr2'
              simp only [Bool.cond_true] at hr2'
              simp only [hge, ↓reduceIte]; rw [hkeq]; exact hr2'
            · have hcf : (eqc.val e.V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr (mt heq_iff.mp hkeq)
              rw [hcf] at hr2'
              simp only [Bool.cond_false] at hr2'
              by_cases hge : n - 1 - (m + 1) ≤ (ia.val e.V w).toNat
              · have hge' : n - 1 - m ≤ (ia.val e.V w).toNat := by omega
                simp only [hge', ↓reduceIte] at hr2'
                simp only [hge, ↓reduceIte]; exact hr2'
              · have hge' : ¬ (n - 1 - m ≤ (ia.val e.V w).toNat) := by omega
                simp only [hge', ↓reduceIte] at hr2'
                simp only [hge, ↓reduceIte]; exact hr2'
        have hfinish : ∀ {s0 : SS} (hlt : Good e s0 → (ia.val e.V w).toNat < n),
            Wp (do
              let r ← (List.range (n - 1)).foldlM (fun acc j => do
                let k := n - 2 - j
                iteSV (← eqN w ia (.imm k)) es[k]! acc) es[n - 1]!
              pure (SOut.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst r, steps := s.steps + 1 }))
              s0 (Post (c := c) (p := p) e pm ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩) := by
          intro s0 hlt
          have hlast_ok : SVOK e.V es[n - 1]! ces[n - 1]! := by
            rw [getElem!_pos es (n - 1) (by omega), getElem!_pos ces (n - 1) (by omega)]
            have h1' := SVsOK.getElem hvv (n - 1) (by omega) (by simp [hces_len]; omega)
            simpa using h1'
          refine wp_bind (hfold_aux (n - 1) (Nat.le_refl _) es[n - 1]! (fun g0 => ⟨hlt g0, hlast_ok⟩)
            fun r s' hle hr' => wp_pure fun g => ?_)
          have hlt' : (ia.val e.V w).toNat < n := hlt (g.mono hle)
          have hok_r : SVOK e.V r ces[(ia.val e.V w).toNat]! := by
            have := hr' g
            simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at this
            exact this
          unfold Eval.step
          simp only [hci, hcv, hci', hidx_nat, hud]
          have hget : ces.getD (ia.val e.V w).toNat pz = ces[(ia.val e.V w).toNat]! := by
            rw [getElem!_pos ces (ia.val e.V w).toNat (by omega)]
            simp [Array.getD, show (ia.val e.V w).toNat < ces.size by omega]
          rw [hget]
          exact sim_put hr hsteps haux hok_r _ _ _ _ _
        by_cases hlt_pow : es.length < 2 ^ w
        · simp only [hlt_pow, ↓reduceIte, bind_assoc]
          refine wp_bind (wp_cmp e (by decide) fun c1 s1 h1 vc1 =>
            wp_bind (wp_oblige e fun s2 h2 ho2 => hfinish fun g2 => ?_))
          have hc1 := vc1 (g2.mono h2)
          have hob := ho2 g2
          unfold holds at hob; rw [hc1] at hob
          simp only [Node.sem, setWidth1, BitVec.getLsbD_ofBool, decide_true,
            Bool.true_and, BitVec.ult_eq_decide, Arg.val, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt_pow, decide_eq_true_eq] at hob
          have : n = es.length := Nat.min_eq_left (Nat.le_of_lt hlt_pow)
          rw [this]; exact hob
        · simp only [hlt_pow, ↓reduceIte, pure_bind]
          refine hfinish fun _ => ?_
          have : n = 2 ^ w := Nat.min_eq_right (Nat.le_of_not_lt hlt_pow)
          rw [this]; exact BitVec.isLt _
    | _ => rw [hcv] at hvv; simp [SVOK] at hvv
  | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .vec _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

private theorem isUnset_false_of_svok {V : Nat → PBV} {sv : SV} {v : Val}
    (h : SVOK V sv v) (hu : sv.isUnset = false) : Eval.isUnset v = false := by
  cases v with
  | undef ty => cases sv <;> simp [SVOK, SV.isUnset] at h hu
  | _ => rfl

include hc in
theorem sim_insertelement {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v ev idx : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.insertelement v ev idx pz, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr v fun sv hvv => ?_)
  refine wp_bind (wp_fetchS e hr ev fun sev hevv => ?_)
  refine wp_bind (wp_fetch e hr idx fun si hui hiv => ?_)
  match sv, si with
  | .vec es, .int w ia =>
    cases hcv : fetch regs v with
    | vec ces =>
      rw [hcv] at hvv
      have hces_len : es.length = ces.size := by simpa using hvv.length
      have hci' : fetch regs idx = .int w (u64 (ia.val e.V w)) := hiv
      by_cases heu : sev.isUnset = true
      · simp only [heu, ↓reduceIte]; exact wp_unsup
      · have heuF : sev.isUnset = false := Bool.eq_false_iff.mpr heu
        simp only [heuF, Bool.false_eq_true, ↓reduceIte]
        have hev_nu : Eval.isUnset (fetch regs ev) = false := isUnset_false_of_svok hevv heuF
        refine wp_if_unsup fun hok => ?_
        simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
        obtain ⟨⟨h0, hw⟩, hpos⟩ := hok
        have hidx_nat : Eval.indexOf (.int w (u64 (ia.val e.V w))) = some (ia.val e.V w).toNat := by
          simp [Eval.indexOf, u64_toNat_val hw]
        have hud : hasUndef (.int w (u64 (ia.val e.V w))) = false := rfl
        cases hia : ia with
        | imm k =>
          rw [hia] at hci' hidx_nat hud
          by_cases hk : k < es.length ∧ k < 2 ^ w
          · simp only [hk.1, hk.2, decide_true, Bool.and_self, ↓reduceIte]
            refine wp_pure fun _ => ?_
            have hval : ((Arg.imm k).val e.V w).toNat = k := by
              simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk.2]
            unfold Eval.step
            simp only [hci, hcv, hci']
            rw [hev_nu]
            simp only [Eval.isUnset, Bool.false_or, Bool.or_false,
              Bool.false_eq_true, ↓reduceIte, hidx_nat, hval, hud, show k < ces.size by omega]
            have hvv' : SVsOK e.V es ces.toList := hvv
            have hset : SVOK e.V (.vec (es.set k sev)) (.vec (ces.set! k (fetch regs ev))) := by
              show SVsOK e.V (es.set k sev) (ces.set! k (fetch regs ev)).toList
              have hset_eq : (ces.set! k (fetch regs ev)).toList = ces.toList.set k (fetch regs ev) := by
                simp [Array.set!, Array.toList_setIfInBounds]
              rw [hset_eq]
              exact svsOK_set k hvv' hevv
            exact sim_put hr hsteps haux hset _ _ _ _ _
          · have hkf : (decide (k < es.length) && decide (k < 2 ^ w)) = false := by
              by_cases h1 : k < es.length
              · by_cases h2 : k < 2 ^ w
                · exact absurd ⟨h1, h2⟩ hk
                · simp [h1, h2]
              · simp [h1]
            simp only [hkf, Bool.false_eq_true, ↓reduceIte]
            refine wp_bind (wp_oblige e fun s1 h1 ho1 => wp_pure fun g => ?_)
            have hbot := ho1 g; simp [holds, Arg.val] at hbot
        | node id =>
          simp only []
          rw [← hia]
          refine wp_bind (wp_discard (wp_defined fun _ => ?_))
          refine wp_bind (wp_discard (wp_defined fun _ => ?_))
          have hfinish : ∀ {s0 : SS} (hlt : Good e s0 → (ia.val e.V w).toNat < es.length),
              Wp (do
                let es' ← (List.range es.length).mapM fun j =>
                  if j < 2 ^ w then do iteSV (← eqN w ia (.imm j)) sev es[j]!
                  else pure es[j]!
                pure (SOut.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst (.vec es'), steps := s.steps + 1 }))
                s0 (Post (c := c) (p := p) e pm ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩) := by
            intro s0 hlt
            have hstep : ∀ j s1 (Q1 : SV → SS → Prop),
                (∀ b s2, SLe s1 s2 → (Good e s2 → j < es.length →
                  SVOK e.V b (if (ia.val e.V w).toNat = j then fetch regs ev else ces[j]!)) → Q1 b s2) →
                Wp (if j < 2 ^ w then do iteSV (← eqN w ia (.imm j)) sev es[j]! else pure es[j]!) s1 Q1 := by
              intro j s1 Q1 k1
              by_cases hjpow : j < 2 ^ w
              · simp only [hjpow, ↓reduceIte]
                refine wp_bind (wp_eqN e fun eqc s2 h2 veq => ?_)
                by_cases hjlt : j < es.length
                · have hj_ok : SVOK e.V es[j]! ces[j]! := by
                    rw [getElem!_pos es j hjlt, getElem!_pos ces j (by omega)]
                    have h1' := SVsOK.getElem hvv j hjlt (by simp [hces_len]; omega)
                    simpa using h1'
                  refine wp_iteSV e eqc sev es[j]! hevv hj_ok fun r s3 h3 hr3 =>
                    k1 r s3 (h2.trans h3) fun g _ => ?_
                  have hr3' := hr3 g
                  have veq' := veq (g.mono h3)
                  unfold holds at veq'
                  have himm : ((Arg.imm j).val e.V w).toNat = j := by
                    simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjpow]
                  have heq_iff : (eqc.val e.V 1).getLsbD 0 = true ↔ (ia.val e.V w).toNat = j := by
                    rw [veq']
                    constructor
                    · intro he
                      have := congrArg BitVec.toNat he
                      rwa [himm] at this
                    · intro he
                      apply BitVec.eq_of_toNat_eq
                      rw [himm, he]
                  by_cases hjeq : (ia.val e.V w).toNat = j
                  · rw [heq_iff.mpr hjeq] at hr3'
                    simp only [Bool.cond_true] at hr3'
                    simp only [hjeq, ↓reduceIte]; exact hr3'
                  · have hcf : (eqc.val e.V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr (mt heq_iff.mp hjeq)
                    rw [hcf] at hr3'
                    simp only [Bool.cond_false] at hr3'
                    simp only [hjeq, ↓reduceIte]; exact hr3'
                · intro r s3 hrun
                  have hle : SLe s2 s3 := (iteSV_sle e eqc sev es[j]! r s3 hrun).1
                  exact ⟨hle, k1 r s3 (h2.trans hle) fun _ hj => absurd hj hjlt⟩
              · simp only [hjpow, ↓reduceIte]
                refine wp_pure (k1 es[j]! s1 (SLe.refl s1) fun _ hjlt => ?_)
                have hne : (ia.val e.V w).toNat ≠ j := by have := BitVec.isLt (ia.val e.V w); omega
                simp only [hne, ↓reduceIte]
                rw [getElem!_pos es j hjlt, getElem!_pos ces j (by omega)]
                have h1' := SVsOK.getElem hvv j hjlt (by simp [hces_len]; omega)
                simpa using h1'
            refine wp_bind (wp_mapM_sm (e := e) hstep (List.range es.length) fun es' s' hle hes' =>
              wp_pure fun g => ?_)
            have hlt' : (ia.val e.V w).toNat < es.length := hlt (g.mono hle)
            obtain ⟨hlen, hall⟩ := hes' g
            have hlen' : es'.length = es.length := by simpa using hlen
            unfold Eval.step
            simp only [hci, hcv, hci']
            rw [hev_nu]
            simp only [Eval.isUnset, Bool.false_or, Bool.or_false,
              Bool.false_eq_true, ↓reduceIte, hidx_nat, hud, show (ia.val e.V w).toNat < ces.size by omega]
            have hsv_res : SVOK e.V (.vec es') (.vec (ces.set! (ia.val e.V w).toNat (fetch regs ev))) := by
              show SVsOK e.V es' (ces.set! (ia.val e.V w).toNat (fetch regs ev)).toList
              refine svsOK_of_getElem (by simp [Array.set!, hlen', hces_len]) fun j hj1 hj2 => ?_
              have hjlt : j < es.length := by omega
              have h1 := hall j (by simp [hjlt]) hj1
              simp only [List.getElem_range] at h1
              have h1' := h1 hjlt
              have hget : (ces.set! (ia.val e.V w).toNat (fetch regs ev)).toList[j] =
                  if (ia.val e.V w).toNat = j then fetch regs ev else ces[j]! := by
                simp only [Array.set!, Array.toList_setIfInBounds, List.getElem_set]
                by_cases hjeq : (ia.val e.V w).toNat = j
                · simp [hjeq]
                · simp [hjeq, getElem!_pos ces j (by omega)]
              rw [hget]; exact h1'
            exact sim_put hr hsteps haux hsv_res _ _ _ _ _
          by_cases hlt_pow : es.length < 2 ^ w
          · simp only [hlt_pow, ↓reduceIte, bind_assoc]
            refine wp_bind (wp_cmp e (by decide) fun c1 s1 h1 vc1 =>
              wp_bind (wp_oblige e fun s2 h2 ho2 => hfinish fun g2 => ?_))
            have hc1 := vc1 (g2.mono h2)
            have hob := ho2 g2
            unfold holds at hob; rw [hc1] at hob
            simp only [Node.sem, setWidth1, BitVec.getLsbD_ofBool, decide_true,
              Bool.true_and, BitVec.ult_eq_decide, Arg.val, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hlt_pow, decide_eq_true_eq] at hob
            exact hob
          · simp only [hlt_pow, ↓reduceIte, pure_bind]
            exact hfinish fun _ => by have := BitVec.isLt (ia.val e.V w); omega
    | _ => rw [hcv] at hvv; simp [SVOK] at hvv
  | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .vec _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

include hc in
theorem sim_shufflevector {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a b : Opnd} {sh : Shuf}
    {ud : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.shufflevector a b sh ud, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => ?_)
  refine wp_bind (wp_fetchS e hr b fun sb hsb => ?_)
  match sa, sb with
  | .vec as, .vec bs =>
    cases hca : fetch regs a with
    | vec cas =>
      cases hcb : fetch regs b with
      | vec cbs =>
        rw [hca] at hsa; rw [hcb] at hsb
        refine wp_bind (wp_shuffleSV e hsa hsb sh ud fun rs s1 h1 hrs => wp_pure fun g => ?_)
        obtain ⟨v', hsh, hsv⟩ := hrs g
        unfold Eval.step; simp only [hci, hca, hcb, hsh]
        exact sim_put hr hsteps haux hsv _ _ _ _ _
      | _ => rw [hcb] at hsb; simp [SVOK] at hsb
    | _ => rw [hca] at hsa; simp [SVOK] at hsa
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

include hc in
theorem sim_extractvalue {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a : Opnd} {idx : List Nat}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.extractvalue a idx, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => ?_)
  refine wp_bind (wp_extractSV e sa idx hsa fun r s1 h1 hr1 => wp_pure fun g => ?_)
  obtain ⟨v', hex, hsv⟩ := hr1 g
  unfold Eval.step; simp only [hci, hex]
  exact sim_put hr hsteps haux hsv _ _ _ _ _

include hc in
theorem sim_insertvalue {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a ev : Opnd} {idx : List Nat}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.insertvalue a ev idx, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => ?_)
  refine wp_bind (wp_fetchS e hr ev fun sev hsev => ?_)
  by_cases hau : sa.isUnset = true
  · simp only [hau, Bool.true_or, ↓reduceIte]; exact wp_unsup
  · have hauF : sa.isUnset = false := Bool.eq_false_iff.mpr hau
    by_cases heu : sev.isUnset = true
    · simp only [hauF, heu, Bool.false_or, ↓reduceIte]; exact wp_unsup
    · have heuF : sev.isUnset = false := Bool.eq_false_iff.mpr heu
      simp only [hauF, heuF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have ha_nu : Eval.isUnset (fetch regs a) = false := isUnset_false_of_svok hsa hauF
      have he_nu : Eval.isUnset (fetch regs ev) = false := isUnset_false_of_svok hsev heuF
      refine wp_bind (wp_insertSV e sa idx sev hsa hsev fun r s1 h1 hr1 => wp_pure fun g => ?_)
      obtain ⟨v', hinsv, hsv⟩ := hr1 g
      unfold Eval.step
      simp only [hci, ha_nu, he_nu, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hinsv]
      exact sim_put hr hsteps haux hsv _ _ _ _ _

include hc in
theorem sim_sync {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {k : Sync} {rty : Ty}
    {args : Array Opnd} {prio dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.sync k rty args prio, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  cases k with
  | barrier simd =>
    cases simd with
    | true =>
      simp only [hins]
      refine wp_bind (wp_discard (wp_mapM_fetch e hr args.toList fun svs hsvs hun => ?_))
      refine wp_pure fun g => ?_
      obtain ⟨c1, -⟩ := svs_clean hsvs hun
      have e1 : (args.map (fetch regs)).any isUnset = false := by
        rw [← Array.any_toList, Array.toList_map]; exact c1
      unfold Eval.step
      simp only [hci, e1, Bool.false_eq_true, ite_false]
      exact ⟨_, #[], Or.inl ⟨rfl, rfl, rfl, _, rfl⟩,
        ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
    | false =>
      simp only [hins]
      refine wp_bind (wp_discard (wp_mapM_fetch e hr args.toList fun svs hsvs hun => ?_))
      refine wp_pure fun g => ?_
      obtain ⟨c1, -⟩ := svs_clean hsvs hun
      have e1 : (args.map (fetch regs)).any isUnset = false := by
        rw [← Array.any_toList, Array.toList_map]; exact c1
      unfold Eval.step
      simp only [hci, e1, Bool.false_eq_true, ite_false]
      exact ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
        by simp only; omega, haux.priv⟩⟩
  | simd name consts =>
    simp only [hins]
    cases hco : GroupEval.collOf name rty consts c.ftz with
    | error _ => exact wp_unsup
    | ok coll =>
      dsimp only
      cases hk : coll.kind with
      | mma rk =>
        dsimp only
        have hmap_mma2 : ∀ (os : List Opnd) (ss0 : SS) (Q : List SV → SS → Prop),
            (∀ svs s1, SLe ss0 s1 → SVsOK e.V svs (os.map (fetch regs)) →
              (os.map (fetch regs)).any isUnset = false → Q svs s1) →
            Wp (os.mapM fun o => do
              let v ← fetchS s.regs o
              match v with
              | .vec (e0 :: e1 :: rest) =>
                discard (defined e0); discard (defined e1)
                pure (.vec (e0 :: e1 :: rest))
              | _ => unsup "simdgroup_matrix operand") ss0 Q := by
          intro os
          induction os with
          | nil =>
            intro ss0 Q hq
            exact wp_pure (hq [] ss0 (SLe.refl _) trivial rfl)
          | cons o rest ih =>
            intro ss0 Q hq
            simp only [List.mapM_cons]
            have hone : ∀ (s0 : SS) (Q1 : SV → SS → Prop),
                (∀ sv s1, SLe s0 s1 → SVOK e.V sv (fetch regs o) → isUnset (fetch regs o) = false → Q1 sv s1) →
                Wp (do
                  let v ← fetchS s.regs o
                  match v with
                  | .vec (e0 :: e1 :: rest) =>
                    discard (defined e0); discard (defined e1)
                    pure (.vec (e0 :: e1 :: rest))
                  | _ => unsup "simdgroup_matrix operand") s0 Q1 := by
              intro s0 Q1 hq1
              refine wp_bind (wp_fetchS e hr o fun v hv => ?_)
              cases v with
              | vec es =>
                cases es with
                | nil => exact wp_unsup
                | cons e0 es1 =>
                  cases es1 with
                  | nil => exact wp_unsup
                  | cons e1 es2 =>
                    refine wp_bind (wp_discard (wp_defined fun _ => ?_))
                    refine wp_bind (wp_discard (wp_defined fun _ => ?_))
                    refine wp_pure (hq1 (.vec (e0 :: e1 :: es2)) _ (SLe.refl _) hv ?_)
                    cases hfo : fetch regs o with
                    | vec _ => rfl
                    | _ => rw [hfo] at hv; exact hv.elim
              | _ => exact wp_unsup
            refine wp_bind (hone ss0 _ fun sv1 s1 hle1 hsv1 hun1 => ?_)
            refine wp_bind (ih s1 _ fun svs s2 hle2 hsvs huns => ?_)
            refine wp_pure (hq (sv1 :: svs) s2 (hle1.trans hle2) ⟨hsv1, hsvs⟩ ?_)
            simp [List.map_cons, List.any_cons, hun1, huns]
        refine wp_bind (hmap_mma2 args.toList ss _ fun svs s1 hle1 hsvs huns => ?_)
        refine wp_pure fun _ => ?_
        have e1 : (args.map (fetch regs)).any isUnset = false := by
          rw [← Array.any_toList, Array.toList_map]; exact huns
        unfold Eval.step
        simp only [hci, e1, Bool.false_eq_true, ite_false]
        refine ⟨_, args.map (fetch regs), Or.inr ⟨name, rty, consts, rfl, hco, ?_, ?_, ?_⟩,
          ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
        · simpa [Array.toList_map] using hsvs
        · intro hv; simp [hv]
        · intro hv; simp [hv]
      | _ =>
        dsimp only
        refine wp_bind (wp_mapM_fetch e hr args.toList fun svs hsvs hun => ?_)
        refine wp_pure fun g => ?_
        obtain ⟨c1, -⟩ := svs_clean hsvs hun
        have e1 : (args.map (fetch regs)).any isUnset = false := by
          rw [← Array.any_toList, Array.toList_map]; exact c1
        unfold Eval.step
        simp only [hci, e1, Bool.false_eq_true, ite_false]
        refine ⟨_, args.map (fetch regs), Or.inr ⟨name, rty, consts, rfl, hco, ?_, ?_, ?_⟩,
          ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
        · simpa [Array.toList_map] using hsvs
        · intro hv; simp [hv]
        · intro hv; simp [hv]
  | _ => simp only [hins]; exact wp_unsup

include hc in
/-- One step, instruction by instruction. -/
theorem step_wp {s : STh} {t : Thread} (ht : ThOK e.V s t pm)
    (hlane : t.ctx.tidx % Group.SIMD = s.lane ∧ t.ctx.simdWidth = Group.SIMD) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  generalize hins : (c.fns.getD s.fn default).code.getD s.pc default = ins
  obtain ⟨op, dst, line, note⟩ := ins
  cases op with
  | ibin => exact sim_ibin hc e pm ht hins
  | fbin => exact sim_fbin hc e pm ht hins
  | fneg => exact sim_fneg hc e pm ht hins
  | icmp => exact sim_icmp hc e pm ht hins
  | fcmp => exact sim_fcmp hc e pm ht hins
  | freeze => exact sim_freeze hc e pm ht hins
  | select => exact sim_select hc e pm ht hins
  | cast => exact sim_cast hc e pm ht hins
  | gep => exact sim_gep hc e pm ht hins
  | load => exact sim_load hc e pm ht hins
  | store => exact sim_store hc e pm ht hins
  | alloca => exact sim_alloca hc e pm ht hins
  | call => exact sim_call hc e pm ht hins
  | ext => exact sim_ext hc e pm ht hlane hins
  | sync => exact sim_sync hc e pm ht hins
  | extractelement => exact sim_extractelement hc e pm ht hins
  | insertelement => exact sim_insertelement hc e pm ht hins
  | shufflevector => exact sim_shufflevector hc e pm ht hins
  | extractvalue => exact sim_extractvalue hc e pm ht hins
  | insertvalue => exact sim_insertvalue hc e pm ht hins
  | br => exact sim_br hc e pm ht hins
  | condbr => exact sim_condbr hc e pm ht hins
  | switch => exact sim_switch hc e pm ht hins
  | ret => exact sim_ret hc e pm ht hins
  | fault => exact sim_fault e pm hins
  | _ => unfold step; simp only [hins]; exact wp_unsup

end Sim

/-- **One step.** -/
theorem step_sim {c : Code} {p : Eval.Prog}
    (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
    {s : STh} {ss ss' : SS} {o : SOut} (h : (step c s).run ss = .ok (o, ss'))
    {V : Nat → PBV} {m0 mf : Loc → UInt8} (hV : ss'.dag.Cons V m0 mf)
    (hob : ∀ x ∈ ss'.obls, holds V x.1)
    {t : Thread} {pm : Concrete.Priv} (ht : ThOK V s t pm)
    (hlane : t.ctx.tidx % Group.SIMD = s.lane ∧ t.ctx.simdWidth = Group.SIMD) :
    ss.dag.Sub ss'.dag ∧ (∀ x ∈ ss.obls, x ∈ ss'.obls) ∧
    StepSim V c pm o (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook t pm ()) := by
  obtain ⟨hle, hq⟩ := step_wp hc ⟨V, m0, mf⟩ pm ht hlane o ss' h
  exact ⟨hle.sub, hle.obl, hq ⟨hV, hob⟩⟩

end AIRLean.Prove
