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
  unfold step; simp only [hins]
  refine wp_bind (wp_bind (wp_movesS e hr ed.moves fun ss' h' => wp_pure (wp_pure fun _ => ?_)))
  unfold Eval.step; simp only [hci]; exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩

theorem imm_bit {V : Nat → PBV} (b : Nat) : (u64 ((Arg.imm b).val V 1) &&& 1 != 0) = decide (b % 2 = 1) := by
  rw [Symb.SymEval.u64_bit, lsb_imm]

include hc in
theorem sim_condbr {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd : Opnd} {te fe : Edge}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.condbr cnd te fe, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  have hcv' : ∀ x, sc = .int 1 x → fetch regs cnd = .int 1 (u64 (x.val e.V 1)) := fun x hx => by subst hx; exact hcv
  split
  · rename_i b; have hcb := hcv' _ rfl
    refine wp_bind (wp_bind (wp_movesS e hr _ fun ss' h' => wp_pure (wp_pure fun _ => ?_)))
    unfold Eval.step; simp only [hci, hcb, imm_bit]
    by_cases hb : b % 2 = 1 <;>
      (simp only [hb, decide_true, decide_false, ite_true, ite_false] at h' ⊢
       exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩)
  · rename_i x _; have hcb := hcv' _ rfl
    refine wp_bind (wp_bind (wp_movesS e hr _ fun _ ht' => wp_pure (wp_bind (wp_bind
      (wp_movesS e hr _ fun _ hf => wp_pure (wp_pure fun _ => ?_))))))
    unfold Eval.step; simp only [hci, hcb, Symb.SymEval.u64_bit, StepSim]
    cases (x.val e.V 1).getLsbD 0
    · exact ⟨_, rfl, tho_jump hsteps haux _ hf _ _ _⟩
    · exact ⟨_, rfl, tho_jump hsteps haux _ ht' _ _ _⟩
  · exact wp_unsup

private def SwitchCasesOK (V : Nat → PBV) (s : STh) (regs : Array Val) (x : Arg) (w : Nat) :
    List (UInt64 × Edge) → List (Arg × STh) → Prop
  | [], [] => True
  | (v, ed) :: cs, (cnd, th) :: scs =>
      (holds V cnd ↔ v = u64 (x.val V w)) ∧
      (∃ ss', th = { s with pc := ed.pc, regs := ss', steps := s.steps + 1 } ∧
        RegsOK V ss' (applyMoves regs ed.moves)) ∧
      SwitchCasesOK V s regs x w cs scs
  | _, _ => False

private theorem switchTarget_ok {V : Nat → PBV} {s : STh} {regs : Array Val} {x : Arg} {w : Nat}
    {dflt : Edge} {dfltTh : STh} {steps : Nat} (hsteps : steps ≤ s.steps) {allocs : List Val}
    {stack : List Frame} {pm : Concrete.Priv} (haux : ThAux V s allocs stack pm) (ctx : ThreadCtx)
    (n : UInt8) (pend : Nat)
    (hdflt : ThOK V dfltTh ⟨ctx, s.fn, dflt.pc, applyMoves regs dflt.moves, allocs, s.rdst, stack,
      s.depth, steps + 1, n, pend⟩ pm) :
    ∀ {cs : List (UInt64 × Edge)} {scs : List (Arg × STh)}, SwitchCasesOK V s regs x w cs scs →
    ThOK V (switchTarget V scs dfltTh)
      ⟨ctx, s.fn, ((cs.find? (·.1 == u64 (x.val V w))).elim dflt (·.2)).pc,
        applyMoves regs ((cs.find? (·.1 == u64 (x.val V w))).elim dflt (·.2)).moves,
        allocs, s.rdst, stack, s.depth, steps + 1, n, pend⟩ pm
  | [], [], _ => hdflt
  | (v, ed) :: cs, (cnd, th) :: scs, ⟨hiff, ⟨ss', hth, hrg⟩, hrest⟩ => by
    simp only [switchTarget, List.find?_cons]
    by_cases hv : v = u64 (x.val V w)
    · have hc : (cnd.val V 1).getLsbD 0 = true := hiff.mpr hv
      simp only [hc, ↓reduceIte, hv, beq_self_eq_true, Option.elim_some, hth]
      exact tho_jump hsteps haux ed.pc hrg ctx n pend
    · have hc : (cnd.val V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => hv (hiff.mp h)
      simp only [hc, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hv]
      exact switchTarget_ok hsteps haux ctx n pend hdflt hrest
  | [], _ :: _, h | _ :: _, [], h => h.elim

private theorem u64_toNat_val {V : Nat → PBV} {w : Nat} (hw : w ≤ 64) (a : Arg) :
    (u64 (a.val V w)).toNat = (a.val V w).toNat :=
  ProofUtil.u64_ofNat_toNat_of_lt hw (BitVec.isLt _)

private theorem eqN_imm_iff_toNat {V : Nat → PBV} {w k : Nat} {x eqc : Arg}
    (hk : k < 2 ^ w) (h : holds V eqc ↔ x.val V w = (Arg.imm k).val V w) :
    (eqc.val V 1).getLsbD 0 = true ↔ (x.val V w).toNat = k := by
  have himm : ((Arg.imm k).val V w).toNat = k := by simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  rw [show ((eqc.val V 1).getLsbD 0 = true) = holds V eqc from rfl, h]
  exact ⟨fun he => by have := congrArg BitVec.toNat he; rwa [himm] at this,
    fun he => BitVec.eq_of_toNat_eq (by rw [himm, he])⟩

private theorem wpg_switchCases (e : SEnv) {s : STh} {regs : Array Val} (hr : RegsOK e.V s.regs regs)
    {x : Arg} {w : Nat} (hw : w ≤ 64) :
    ∀ (cs : List (UInt64 × Edge)),
    WpG e (cs.mapM fun (v, ed) => do
      let cond ← if v.toNat < 2 ^ w then eqN w x (.imm v.toNat) else pure (.imm 0)
      pure (cond, ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh)))
      (SwitchCasesOK e.V s regs x w cs)
  | [] => WpG.pure trivial
  | (v, ed) :: cs => by
    simp only [List.mapM_cons]
    have htail : ∀ cond, WpG e (do
        let th ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh)
        pure (cond, th))
        fun p => (holds e.V cond ↔ v = u64 (x.val e.V w)) →
          (holds e.V p.1 ↔ v = u64 (x.val e.V w)) ∧
          ∃ ss', p.2 = { s with pc := ed.pc, regs := ss', steps := s.steps + 1 } ∧
            RegsOK e.V ss' (applyMoves regs ed.moves) := fun cond =>
      ((WpG.ofWp fun _ => wp_movesS e hr ed.moves fun ss' h' _ => h').seq fun ss' =>
        WpG.pure (a := { s with pc := ed.pc, regs := ss', steps := s.steps + 1 }) fun h' =>
          ⟨ss', rfl, h'⟩).seq fun th => WpG.pure fun hth hc => ⟨hc, hth⟩
    have hhead : WpG e (do
        let cond ← if v.toNat < 2 ^ w then eqN w x (.imm v.toNat) else pure (.imm 0)
        pure (cond, ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh)))
        fun p => (holds e.V p.1 ↔ v = u64 (x.val e.V w)) ∧
          ∃ ss', p.2 = { s with pc := ed.pc, regs := ss', steps := s.steps + 1 } ∧
            RegsOK e.V ss' (applyMoves regs ed.moves) := by
      by_cases hv : v.toNat < 2 ^ w
      · simp only [hv, ↓reduceIte]
        exact (wpg_eqN e).seq fun cond => (htail cond).mono fun _ h hcond => h (by
          show (cond.val e.V 1).getLsbD 0 = true ↔ _
          rw [eqN_imm_iff_toNat hv hcond, ← UInt64.toNat_inj, u64_toNat_val hw]; exact eq_comm)
      · simp only [hv, ↓reduceIte]
        refine (WpG.pure (a := Arg.imm 0) (P := fun c => holds e.V c ↔ v = u64 (x.val e.V w)) ?_).seq fun cond =>
          (htail cond).mono fun _ h hc => h hc
        refine ⟨fun h => by simp [holds, Arg.val] at h, fun h => ?_⟩
        have h1 := congrArg UInt64.toNat h; rw [u64_toNat_val hw] at h1
        have := BitVec.isLt (x.val e.V w); omega
    exact hhead.seq fun a => (wpg_switchCases e hr hw cs).seq fun xs =>
      WpG.pure fun hxs ha => ⟨ha.1, ha.2, hxs⟩

include hc in
theorem sim_switch {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd : Opnd} {dflt : Edge}
    {cs : Array (UInt64 × Edge)} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.switch cnd dflt cs, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  split
  · rename_i w b; have hcb : fetch regs cnd = _ := hcv
    refine wp_if_unsup fun hb => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; obtain ⟨hb, hw⟩ := hb
    refine wp_bind (wp_bind (wp_movesS e hr _ fun ss' h' => wp_pure (wp_pure fun _ => ?_)))
    have hB : (u64 ((Arg.imm b).val e.V w)).toNat = b := by
      have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
      simp only [Arg.val, Int.u64, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
    have hf : (fun x : UInt64 × Edge => x.1 == u64 ((Arg.imm b).val e.V w)) = (fun x => x.1.toNat == b) := by
      funext x; by_cases h : x.1 = u64 ((Arg.imm b).val e.V w)
      · rw [h, hB]; simp
      · have h' : x.1.toNat ≠ b := fun h' => h (UInt64.toNat_inj.mp (h'.trans hB.symm))
        rw [beq_false_of_ne h, show (x.1.toNat == b) = false by simp [h']]
    unfold Eval.step; simp only [hci, hcb, hf]; exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩
  · rename_i w x _; have hcb : fetch regs cnd = _ := hcv
    refine wp_if_unsup fun hw => ?_; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine wp_bind ((wpg_switchCases e hr hw.2 cs.toList).toWp fun scs _ _ hscs =>
      wp_bind (wp_bind (wp_movesS e hr dflt.moves fun _ hd' => wp_pure (wp_pure fun g => ?_))))
    unfold Eval.step; simp only [hci, hcb, StepSim, List.toList_toArray, ← Array.find?_toList]
    exact ⟨_, rfl, switchTarget_ok hsteps haux ctx notes pend
      (tho_jump hsteps haux dflt.pc hd' ctx notes pend) (hscs g)⟩
  · exact wp_unsup

include hc in
theorem sim_ret {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v : Option Opnd}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ret v, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  have hpr' := priv_free_fold_ok c.L c.ftz haux.allocs haux.priv
  have hret : ∀ (rv : Option SV) (huns : (v.map (fetch regs)).any isUnset = false)
      (hrv : match rv, v.map (fetch regs) with | none, none => True | some x, some y => SVOK e.V x y | _, _ => False),
      StepSim e.V c pm
        (match s.stack with
          | [] => .done
          | ⟨cf, cpc, cregs, calloc, cdst⟩ :: rest =>
            .next ⟨cf, cpc, match rv with | some x => cregs.setIfInBounds s.rdst x | none => cregs,
              calloc, cdst, rest, s.depth - 1, s.steps + 1,
              s.allocs.foldl (fun sp al => sp.setLive al false) s.priv, s.lane⟩)
        (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
          ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm ()) := fun rv huns hrv => by
    unfold Eval.step; simp only [hci, huns, Bool.false_eq_true, ite_false]
    have hstk := haux.stack; cases hs : s.stack with
    | nil => rw [hs] at hstk; cases stack with | nil => exact ⟨_, _, _, rfl⟩ | cons => exact hstk.elim
    | cons sf srest =>
      obtain ⟨cf, cpc, cregs, calloc, cdst⟩ := sf; rw [hs] at hstk
      cases stack with
      | nil => exact hstk.elim
      | cons f frest =>
        obtain ⟨cf', cpc', cregs', calloc', cdst'⟩ := f
        obtain ⟨⟨hfn, hpc, hrg, hall, hrd⟩, hrest⟩ := hstk
        simp only at hfn hpc hrg hall hrd; subst hfn hpc hrd
        cases v with
        | none => cases rv with
          | none => exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hrg, hall, rfl, hrest, rfl, by simp only; omega, hpr'⟩⟩
          | some _ => exact hrv.elim
        | some o => cases rv with
          | none => exact hrv.elim
          | some x => exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hrg.set hrv s.rdst, hall, rfl, hrest, rfl, by simp only; omega, hpr'⟩⟩
  cases v with
  | none =>
    refine wp_bind (wp_pure ?_)
    cases hs : s.stack <;> exact wp_pure fun _ => by simpa [hs] using hret none rfl trivial
  | some o =>
    refine wp_bind (wp_bind (wp_fetch e hr o fun sv hu hv => wp_pure ?_))
    obtain ⟨hu', -⟩ := svok_clean hv hu
    cases hs : s.stack <;> exact wp_pure fun _ => by simpa [hs] using hret (some sv) (by simp [hu']) hv

omit hc in
theorem sim_fault {s : STh} {t : Thread} {f : Fault} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fault f, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  unfold step; simp only [hins]; split; exact wp_unsup; exact wp_pure fun _ => trivial

private theorem svsOK_getElem! {V : Nat → PBV} {es : List SV} {ces : Array Val}
    (hvv : SVsOK V es ces.toList) {k : Nat} (hk : k < es.length) : SVOK V es[k]! ces[k]! := by
  have hlen : es.length = ces.size := by simpa using hvv.length
  rw [getElem!_pos es k hk, getElem!_pos ces k (by omega)]
  exact SVsOK.getElem hvv k hk (by simp; omega)

private theorem wp_vec_imm_oob {α : Type} {why : String} {k n w : Nat} {A B : SM α} {s : SS} {Q : α → SS → Prop}
    (hnk : ¬ (k < n ∧ k < 2 ^ w)) (hB : ∀ {s1 : SS}, (Good e s1 → False) → Wp B s1 Q) :
    Wp (if decide (k < n) && decide (k < 2 ^ w) then A else (oblige (.imm 0) why >>= fun _ => B)) s Q := by
  have hkf : (decide (k < n) && decide (k < 2 ^ w)) = false := by
    by_cases h1 : k < n <;> by_cases h2 : k < 2 ^ w <;> simp_all
  simp only [hkf, Bool.false_eq_true, ↓reduceIte]
  exact wp_bind (wp_oblige e fun _ _ ho1 => hB fun g => by have := ho1 g; simp [holds, Arg.val] at this)

private theorem wpg_vec_idx_bound {α : Type} {why : String} {w len : Nat} {ia : Arg} {K : SM α} {P : α → Prop}
    (hK : WpG e K fun a => (ia.val e.V w).toNat < min len (2 ^ w) → P a) :
    WpG e (if len < 2 ^ w then (cmp .ult w ia (.imm len) >>= fun c1 => oblige c1 why >>= fun _ => K) else K) P := by
  by_cases hlt_pow : len < 2 ^ w
  · simp only [hlt_pow, ↓reduceIte]
    refine (wpg_cmp e (by decide)).seq fun _ => (wpg_oblige e).seq fun _ => hK.mono fun a ha hob vc1 => ha ?_
    unfold holds at hob; rw [vc1] at hob
    simp only [Node.sem, setWidth1, BitVec.getLsbD_ofBool, decide_true, Bool.true_and,
      BitVec.ult_eq_decide, Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow, decide_eq_true_eq] at hob
    rwa [Nat.min_eq_left (Nat.le_of_lt hlt_pow)]
  · simp only [hlt_pow, ↓reduceIte]
    exact hK.mono fun _ ha => ha (by rw [Nat.min_eq_right (Nat.le_of_not_lt hlt_pow)]; exact BitVec.isLt _)

include hc in
theorem sim_extractelement {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v idx : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.extractelement v idx pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr v fun sv hvv => wp_bind (wp_fetch e hr idx fun si _ hiv => ?_))
  match sv, si with
  | .vec es, .int w ia =>
    cases hcv : fetch regs v with
    | vec ces =>
      rw [hcv] at hvv; have hces_len : es.length = ces.size := by simpa using hvv.length
      have hci' : fetch regs idx = .int w (u64 (ia.val e.V w)) := hiv
      refine wp_if_unsup fun hok => ?_
      simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok; obtain ⟨⟨h0, hw⟩, hpos⟩ := hok
      have hidx_nat : Eval.indexOf (.int w (u64 (ia.val e.V w))) = some (ia.val e.V w).toNat := by
        simp [Eval.indexOf, u64_toNat_val hw]
      have hud : hasUndef (.int w (u64 (ia.val e.V w))) = false := rfl
      cases hia : ia with
      | imm k =>
        rw [hia] at hci' hidx_nat hud
        by_cases hk : k < es.length ∧ k < 2 ^ w
        · simp only [hk.1, hk.2, decide_true, Bool.and_self, ↓reduceIte]; refine wp_pure fun _ => ?_
          have hval : ((Arg.imm k).val e.V w).toNat = k := by simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk.2]
          unfold Eval.step; simp only [hci, hcv, hci', hidx_nat, hval, hud]
          have hget : ces.getD k pz = ces[k]! := by rw [getElem!_pos ces k (by omega)]; simp [Array.getD, show k < ces.size by omega]
          rw [hget]; exact sim_put hr hsteps haux (svsOK_getElem! hvv hk.1) _ _ _ _ _
        · exact wp_vec_imm_oob e hk fun hbot => wp_pure fun g => (hbot g).elim
      | node _ =>
        simp only []; rw [← hia]
        refine wp_bind (wp_discard (wp_defined fun _ => ?_))
        let n := min es.length (2 ^ w)
        have hn_pos : 0 < n := Nat.lt_min.mpr ⟨hpos, Nat.two_pow_pos w⟩
        have hn_es : n ≤ es.length := Nat.min_le_left _ _
        have hn_pow : n ≤ 2 ^ w := Nat.min_le_right _ _
        have hfold : ∀ (m : Nat) (_ : m ≤ n - 1) (acc : SV),
            WpG e ((List.range m).foldlM (fun acc j => do let k := n - 2 - j; iteSV (← eqN w ia (.imm k)) es[k]! acc) acc)
              fun r => ((ia.val e.V w).toNat < n ∧ SVOK e.V acc ces[n - 1]!) →
                SVOK e.V r (if n - 1 - m ≤ (ia.val e.V w).toNat then ces[(ia.val e.V w).toNat]! else ces[n - 1]!) := by
          intro m; induction m with
          | zero =>
            intro _ acc; simp only [List.range_zero, List.foldlM_nil]
            exact WpG.pure fun ⟨hlt, hok0⟩ => by split; rwa [show (ia.val e.V w).toNat = n - 1 by omega]; exact hok0
          | succ m ih =>
            intro hm acc; rw [List.range_succ, List.foldlM_append]
            refine (ih (by omega) acc).seq fun r1 => ?_
            simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
            let kv := n - 2 - m
            refine (wpg_eqN e).seq fun eqc => (wpg_iteSV e eqc es[kv]! r1).mono fun r2 hr2 veq hr1 hacc => ?_
            have hok := hr2 ces[kv]! _ (svsOK_getElem! hvv (by omega)) (hr1 hacc)
            have heq_iff := eqN_imm_iff_toNat (by omega : kv < 2 ^ w) veq
            cases hcb : (eqc.val e.V 1).getLsbD 0
            · have hne : (ia.val e.V w).toNat ≠ kv := fun h => by rw [heq_iff.mpr h] at hcb; cases hcb
              rw [hcb] at hok; simp only [Bool.cond_false] at hok
              have hge_iff : n - 1 - (m + 1) ≤ (ia.val e.V w).toNat ↔ n - 1 - m ≤ (ia.val e.V w).toNat := by omega
              rwa [ProofUtil.iff_ite_eq hge_iff]
            · have heq := heq_iff.mp hcb
              rw [hcb] at hok; simp only [Bool.cond_true] at hok
              rw [ite_eq_left (by omega), heq]; exact hok
        refine (wpg_vec_idx_bound e ((hfold (n - 1) (Nat.le_refl _) es[n - 1]!).seq fun r => WpG.pure fun hr' hlt => ?_)) _
        have hok_r : SVOK e.V r ces[(ia.val e.V w).toNat]! := by
          have := hr' ⟨hlt, svsOK_getElem! hvv (by omega)⟩; simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at this; exact this
        unfold Eval.step; simp only [hci, hcv, hci', hidx_nat, hud]
        have hget : ces.getD (ia.val e.V w).toNat pz = ces[(ia.val e.V w).toNat]! := by
          rw [getElem!_pos ces (ia.val e.V w).toNat (by omega)]; simp [Array.getD, show (ia.val e.V w).toNat < ces.size by omega]
        rw [hget]; exact sim_put hr hsteps haux hok_r _ _ _ _ _
    | _ => rw [hcv] at hvv; simp [SVOK] at hvv
  | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .vec _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

private theorem isUnset_false_of_svok {V : Nat → PBV} {sv : SV} {v : Val}
    (h : SVOK V sv v) (hu : sv.isUnset = false) : Eval.isUnset v = false := by
  cases v with | undef _ => cases sv <;> simp [SVOK, SV.isUnset] at h hu | _ => rfl

include hc in
theorem sim_insertelement {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v ev idx : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.insertelement v ev idx pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr v fun sv hvv => wp_bind (wp_fetchS e hr ev fun sev hevv =>
    wp_bind (wp_fetch e hr idx fun si _ hiv => ?_)))
  match sv, si with
  | .vec es, .int w ia =>
    cases hcv : fetch regs v with
    | vec ces =>
      rw [hcv] at hvv; have hces_len : es.length = ces.size := by simpa using hvv.length
      have hci' : fetch regs idx = .int w (u64 (ia.val e.V w)) := hiv
      by_cases heu : sev.isUnset = true
      · simp only [heu, ↓reduceIte]; exact wp_unsup
      · have heuF : sev.isUnset = false := Bool.eq_false_iff.mpr heu
        simp only [heuF, Bool.false_eq_true, ↓reduceIte]
        have hev_nu : Eval.isUnset (fetch regs ev) = false := isUnset_false_of_svok hevv heuF
        refine wp_if_unsup fun hok => ?_
        simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok; obtain ⟨⟨h0, hw⟩, hpos⟩ := hok
        have hidx_nat : Eval.indexOf (.int w (u64 (ia.val e.V w))) = some (ia.val e.V w).toNat := by
          simp [Eval.indexOf, u64_toNat_val hw]
        have hud : hasUndef (.int w (u64 (ia.val e.V w))) = false := rfl
        cases hia : ia with
        | imm k =>
          rw [hia] at hci' hidx_nat hud
          by_cases hk : k < es.length ∧ k < 2 ^ w
          · simp only [hk.1, hk.2, decide_true, Bool.and_self, ↓reduceIte]; refine wp_pure fun _ => ?_
            have hval : ((Arg.imm k).val e.V w).toNat = k := by simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk.2]
            unfold Eval.step; simp only [hci, hcv, hci']; rw [hev_nu]
            simp only [Eval.isUnset, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
              hidx_nat, hval, hud, show k < ces.size by omega]
            have hset : SVOK e.V (.vec (es.set k sev)) (.vec (ces.set! k (fetch regs ev))) := by
              show SVsOK e.V (es.set k sev) (ces.set! k (fetch regs ev)).toList
              rw [show (ces.set! k (fetch regs ev)).toList = ces.toList.set k (fetch regs ev) by simp [Array.set!, Array.toList_setIfInBounds]]
              exact svsOK_set k hvv hevv
            exact sim_put hr hsteps haux hset _ _ _ _ _
          · exact wp_vec_imm_oob e hk fun hbot => wp_pure fun g => (hbot g).elim
        | node _ =>
          simp only []; rw [← hia]
          refine wp_bind (wp_discard (wp_defined fun _ => wp_bind (wp_discard (wp_defined fun _ => ?_))))
          have hstep : ∀ j, WpG e (if j < 2 ^ w then do iteSV (← eqN w ia (.imm j)) sev es[j]! else pure es[j]!)
              fun b => j < es.length → SVOK e.V b (if (ia.val e.V w).toNat = j then fetch regs ev else ces[j]!) := fun j => by
            by_cases hjpow : j < 2 ^ w
            · simp only [hjpow, ↓reduceIte]
              refine (wpg_eqN e).seq fun eqc => (wpg_iteSV e eqc sev es[j]!).mono fun r hr3 veq hjlt => ?_
              have hok := hr3 (fetch regs ev) ces[j]! hevv (svsOK_getElem! hvv hjlt)
              have heq_iff := eqN_imm_iff_toNat hjpow veq
              cases hcb : (eqc.val e.V 1).getLsbD 0
              · have hne : (ia.val e.V w).toNat ≠ j := fun h => by rw [heq_iff.mpr h] at hcb; cases hcb
                rw [hcb] at hok; simp [hne] at hok ⊢; exact hok
              · rw [hcb] at hok; simp [heq_iff.mp hcb] at hok ⊢; exact hok
            · simp only [hjpow, ↓reduceIte]
              refine WpG.pure fun hjlt => ?_
              have hne : (ia.val e.V w).toNat ≠ j := by have := BitVec.isLt (ia.val e.V w); omega
              simp only [hne, ↓reduceIte]; exact svsOK_getElem! hvv hjlt
          refine (wpg_vec_idx_bound e ((wpg_mapM e hstep (List.range es.length)).seq fun es' => WpG.pure fun ⟨hlen, hall⟩ hlt => ?_)) _
          have hlt' : (ia.val e.V w).toNat < es.length := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
          have hlen' : es'.length = es.length := by simpa using hlen
          unfold Eval.step; simp only [hci, hcv, hci']; rw [hev_nu]
          simp only [Eval.isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hidx_nat, hud,
            show (ia.val e.V w).toNat < ces.size by omega]
          have hsv_res : SVOK e.V (.vec es') (.vec (ces.set! (ia.val e.V w).toNat (fetch regs ev))) := by
            show SVsOK e.V es' (ces.set! (ia.val e.V w).toNat (fetch regs ev)).toList
            refine svsOK_of_getElem (by simp [Array.set!, hlen', hces_len]) fun j hj1 _ => ?_
            have hjlt : j < es.length := by omega
            have h1' := hall j (by simp [hjlt]) hj1; simp only [List.getElem_range] at h1'
            have hget : (ces.set! (ia.val e.V w).toNat (fetch regs ev)).toList[j]'(by simp [Array.set!]; omega) =
                if (ia.val e.V w).toNat = j then fetch regs ev else ces[j]! := by
              simp only [Array.set!, Array.toList_setIfInBounds, List.getElem_set]
              by_cases hjeq : (ia.val e.V w).toNat = j <;> simp [hjeq, getElem!_pos ces j (by omega)]
            rw [hget]; exact h1' hjlt
          exact sim_put hr hsteps haux hsv_res _ _ _ _ _
    | _ => rw [hcv] at hvv; simp [SVOK] at hvv
  | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .vec _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

include hc in
theorem sim_shufflevector {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a b : Opnd} {sh : Shuf}
    {ud : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.shufflevector a b sh ud, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => wp_bind (wp_fetchS e hr b fun sb hsb => ?_))
  match sa, sb with
  | .vec as, .vec bs =>
    cases hca : fetch regs a with
    | vec cas =>
      cases hcb : fetch regs b with
      | vec cbs =>
        rw [hca] at hsa; rw [hcb] at hsb
        refine wp_bind (wp_shuffleSV e hsa hsb sh ud fun _ _ _ hrs => wp_pure fun g => ?_)
        obtain ⟨_, hsh, hsv⟩ := hrs g; unfold Eval.step; simp only [hci, hca, hcb, hsh]
        exact sim_put hr hsteps haux hsv _ _ _ _ _
      | _ => rw [hcb] at hsb; simp [SVOK] at hsb
    | _ => rw [hca] at hsa; simp [SVOK] at hsa
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

include hc in
theorem sim_extractvalue {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a : Opnd} {idx : List Nat}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.extractvalue a idx, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => wp_bind (wp_extractSV e sa idx hsa fun _ _ _ hr1 => wp_pure fun g => ?_))
  obtain ⟨_, hex, hsv⟩ := hr1 g; unfold Eval.step; simp only [hci, hex]; exact sim_put hr hsteps haux hsv _ _ _ _ _

include hc in
theorem sim_insertvalue {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a ev : Opnd} {idx : List Nat}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.insertvalue a ev idx, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => wp_bind (wp_fetchS e hr ev fun sev hsev => ?_))
  by_cases hau : sa.isUnset = true
  · simp only [hau, Bool.true_or, ↓reduceIte]; exact wp_unsup
  · have hauF : sa.isUnset = false := Bool.eq_false_iff.mpr hau
    by_cases heu : sev.isUnset = true
    · simp only [hauF, heu, Bool.false_or, ↓reduceIte]; exact wp_unsup
    · have heuF : sev.isUnset = false := Bool.eq_false_iff.mpr heu
      simp only [hauF, heuF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      refine wp_bind (wp_insertSV e sa idx sev hsa hsev fun _ _ _ hr1 => wp_pure fun g => ?_)
      obtain ⟨_, hinsv, hsv⟩ := hr1 g
      unfold Eval.step
      simp only [hci, isUnset_false_of_svok hsa hauF, isUnset_false_of_svok hsev heuF,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, hinsv]
      exact sim_put hr hsteps haux hsv _ _ _ _ _

include hc in
theorem sim_sync {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {k : Sync} {rty : Ty}
    {args : Array Opnd} {prio dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.sync k rty args prio, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; cases k with
  | barrier simd =>
    cases simd with
    | true =>
      simp only [hins]
      refine wp_bind (wp_discard (wp_mapM_fetch e hr args.toList fun _ hsvs hun => wp_pure fun _ => ?_))
      have e1 : (args.map (fetch regs)).any isUnset = false := by rw [← Array.any_toList, Array.toList_map]; exact (svs_clean hsvs hun).1
      unfold Eval.step; simp only [hci, e1, Bool.false_eq_true, ite_false]
      exact ⟨_, #[], Or.inl ⟨rfl, rfl, rfl, _, rfl⟩, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
    | false =>
      simp only [hins]
      refine wp_bind (wp_mapM_fetch e hr args.toList fun _ hsvs hun => wp_pure fun _ => ?_)
      have e1 : (args.map (fetch regs)).any isUnset = false := by rw [← Array.any_toList, Array.toList_map]; exact (svs_clean hsvs hun).1
      unfold Eval.step; simp only [hci, e1, Bool.false_eq_true, ite_false]
      exact ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
  | simd name consts =>
    simp only [hins]
    cases hco : GroupEval.collOf name rty consts c.ftz with
    | error _ => exact wp_unsup
    | ok coll =>
      dsimp only
      have hsimd_done : ∀ (svs : List SV), SVsOK e.V svs (args.toList.map (fetch regs)) →
          (args.toList.map (fetch regs)).any isUnset = false →
          StepSim e.V c pm
            (.coll line prio coll svs.toArray (if rty == .void then none else some dst)
              { s with pc := s.pc + 1, steps := s.steps + 1 })
            (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
              ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm ()) := fun svs hsvs huns => by
        have e1 : (args.map (fetch regs)).any isUnset = false := by rw [← Array.any_toList, Array.toList_map]; exact huns
        unfold Eval.step; simp only [hci, e1, Bool.false_eq_true, ite_false]
        exact ⟨_, args.map (fetch regs),
          Or.inr ⟨name, rty, consts, rfl, hco, by simpa [Array.toList_map] using hsvs,
            fun hv => by simp [hv], fun hv => by simp [hv]⟩,
          ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
      cases hk : coll.kind with
      | mma _ =>
        dsimp only
        refine wp_bind ((wpg_mapM e (R := fun o sv => SVOK e.V sv (fetch regs o) ∧ isUnset (fetch regs o) = false)
          (fun o _ => wp_bind (wp_fetchS e hr o fun v hv => by
            match v with
            | .vec (e0 :: e1 :: es2) =>
              refine wp_bind (wp_discard (wp_defined fun _ => wp_bind (wp_discard (wp_defined fun _ =>
                wp_pure fun _ => ⟨hv, ?_⟩))))
              cases hfo : fetch regs o with | vec _ => rfl | _ => rw [hfo] at hv; exact hv.elim
            | .vec [] | .vec [_] | .int _ _ | .flt _ _ | .ptr _ _ _ | .agg _ | .unset => exact wp_unsup))
          args.toList).toWp fun svs _ _ hsvs => wp_pure fun g => ?_)
        obtain ⟨hlen, hall⟩ := hsvs g
        refine hsimd_done svs
          (svsOK_of_getElem (by simp [hlen]) fun i h1 _ => by have := hall i (by omega) h1; simp only [List.getElem_map]; exact this.1)
          (List.any_eq_false.mpr fun v hv => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
            have hi' : i < args.toList.length := by simpa using hi
            simpa only [List.getElem_map] using Bool.eq_false_iff.mp (hall i hi' (by omega)).2)
      | _ =>
        dsimp only
        exact wp_bind (wp_mapM_fetch e hr args.toList fun svs hsvs hun =>
          wp_pure fun _ => hsimd_done svs hsvs (svs_clean hsvs hun).1)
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
