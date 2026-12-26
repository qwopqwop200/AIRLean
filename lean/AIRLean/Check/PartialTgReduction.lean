import AIRLean.IR.Syntax
import AIRLean.Symb.PartialTg

/-!
# Partial-Threadgroup Reduction Uninitialized-Tail Analyzer & Witness Verifier

Static AIR lead finder (`findPartialTgRedLeads`) and concrete uninitialized-tail witness verifier
(`verifyPartialTgRedWitness`) for partial edge threadgroups without tail zero-initialization.
-/

namespace AIRLean.Check.PartialTgReduction
open AIRLean.IR

inductive ReductionScope where | threadLevel | simdgroupLevel
  deriving Repr, DecidableEq, Inhabited

structure PartialTgRedLead where
  fnName : String
  storeLine : Nat
  barrierLine : Nat
  loadLine : Nat
  deriving Repr, DecidableEq, Inhabited

def isTgPtr : Value → Bool
  | .local _ (.ptr _ 3) | .global _ (.ptr _ 3) | .null (.ptr _ 3)
  | .undef (.ptr _ 3) | .poison (.ptr _ 3) | .zero (.ptr _ 3) | .cexpr (.ptr _ 3) _ => true
  | _ => false

def isTgStore (i : Instr) : Bool := match i.op with | .store _ ptr _ => isTgPtr ptr | _ => false
def isTgLoad (i : Instr) : Bool := match i.op with | .load _ ptr _ => isTgPtr ptr | _ => false
def isTgBarrier (i : Instr) : Bool := match i.op with | .call c _ _ _ => c == "air.wg.barrier" | _ => false

def fnInstrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)

structure ScanSt where
  storeLine : Option Nat := none
  barrierLine : Option Nat := none
  leads : List PartialTgRedLead := []
  deriving Repr, DecidableEq, Inhabited

def scanStep (fnName : String) (s : ScanSt) (i : Instr) : ScanSt :=
  if isTgStore i then { s with storeLine := s.storeLine.orElse fun _ => some i.line }
  else if isTgBarrier i then match s.storeLine with
    | some _ => { s with barrierLine := s.barrierLine.orElse fun _ => some i.line }
    | none => s
  else if isTgLoad i then match s.storeLine, s.barrierLine with
    | some sl, some bl =>
      { s with leads := { fnName, storeLine := sl, barrierLine := bl, loadLine := i.line } :: s.leads }
    | _, _ => s
  else s

def findFnLeads (f : Function) : List PartialTgRedLead :=
  ((fnInstrs f).foldl (scanStep f.name) {}).leads.reverse

def findPartialTgRedLeads (m : Module) : List PartialTgRedLead := m.functions.flatMap findFnLeads

/-! ## Static Analyzer Soundness Proof -/

def ScanInv (fnName : String) (xs : List Instr) (s : ScanSt) : Prop :=
  (∀ sl, s.storeLine = some sl → ∃ i ∈ xs, i.line = sl ∧ isTgStore i = true) ∧
  (∀ bl, s.barrierLine = some bl → ∃ i ∈ xs, i.line = bl ∧ isTgBarrier i = true) ∧
  (∀ lead ∈ s.leads, lead.fnName = fnName ∧
    (∃ i ∈ xs, i.line = lead.storeLine ∧ isTgStore i = true) ∧
    (∃ j ∈ xs, j.line = lead.barrierLine ∧ isTgBarrier j = true) ∧
    (∃ k ∈ xs, k.line = lead.loadLine ∧ isTgLoad k = true))

private theorem orElse_some_inv {xs : List Instr} {p : Instr → Bool} {cur : Option Nat} {i : Instr}
    (hcur : ∀ l, cur = some l → ∃ x ∈ xs, x.line = l ∧ p x = true) (hi : i ∈ xs) (hp : p i = true) :
    ∀ l, (cur.orElse fun _ => some i.line) = some l → ∃ x ∈ xs, x.line = l ∧ p x = true := by
  intro l hl; cases cur with
  | none => simp at hl; subst hl; exact ⟨i, hi, rfl, hp⟩
  | some prev => simp at hl; subst hl; exact hcur prev rfl

private theorem scanStep_inv (fnName : String) (xs : List Instr) (s : ScanSt) (i : Instr)
    (hInv : ScanInv fnName xs s) (hi : i ∈ xs) : ScanInv fnName xs (scanStep fnName s i) := by
  obtain ⟨hS, hB, hL⟩ := hInv
  unfold scanStep; split
  · exact ⟨orElse_some_inv hS hi ‹_›, hB, hL⟩
  · split
    · cases hs : s.storeLine with
      | none => exact ⟨hS, hB, hL⟩
      | some sl =>
        refine ⟨fun sl' h => hS sl' (by simpa [hs] using h), orElse_some_inv hB hi ‹_›, hL⟩
    · split
      · cases hs : s.storeLine with
        | none => exact ⟨hS, hB, hL⟩
        | some sl => cases hb : s.barrierLine with
          | none => exact ⟨hS, hB, hL⟩
          | some bl =>
            refine ⟨fun sl' h => hS sl' (by simpa [hs] using h),
              fun bl' h => hB bl' (by simpa [hb] using h), fun lead hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | ht
            · exact ⟨rfl, hS sl hs, hB bl hb, ⟨i, hi, rfl, ‹_›⟩⟩
            · exact hL lead ht
      · exact ⟨hS, hB, hL⟩

private theorem scanFold_inv (fnName : String) (xs : List Instr) :
    ∀ (ys : List Instr) (s : ScanSt), (∀ i ∈ ys, i ∈ xs) → ScanInv fnName xs s →
      ScanInv fnName xs (ys.foldl (scanStep fnName) s)
  | [], _, _, h => h
  | y :: ys, s, hsub, h =>
    scanFold_inv fnName xs ys _ (fun i hi => hsub i (List.mem_cons_of_mem _ hi))
      (scanStep_inv fnName xs s y h (hsub y List.mem_cons_self))

theorem partialTgRed_lead_sound (m : Module) (lead : PartialTgRedLead)
    (h : lead ∈ findPartialTgRedLeads m) :
    ∃ fn ∈ m.functions, lead.fnName = fn.name ∧
      (∃ i ∈ fnInstrs fn, i.line = lead.storeLine ∧ isTgStore i = true) ∧
      (∃ j ∈ fnInstrs fn, j.line = lead.barrierLine ∧ isTgBarrier j = true) ∧
      (∃ k ∈ fnInstrs fn, k.line = lead.loadLine ∧ isTgLoad k = true) := by
  obtain ⟨fn, hfn, hlead⟩ := List.mem_flatMap.mp h
  have hinv := scanFold_inv fn.name (fnInstrs fn) (fnInstrs fn) {} (fun _ hi => hi)
    ⟨(by intro _ hc; cases hc), (by intro _ hc; cases hc), (by intro _ hm; cases hm)⟩
  exact ⟨fn, hfn, hinv.2.2 lead (List.mem_reverse.mp hlead)⟩

/-! ## Witness Verifier for Uninitialized Reduction Tails -/

def simdgroupsFor (threads simdWidth : Nat) : Nat :=
  if simdWidth == 0 then 0 else (threads + simdWidth - 1) / simdWidth

structure PartialTgRedConfig where
  kernel : String
  scope : ReductionScope
  dispatchTgSize : Nat
  actualTgSize : Nat
  simdWidth : Nat := 32
  readSlots : Nat
  zeroInitTail : Bool := false
  deriving Repr, DecidableEq, Inhabited

def slotsFor (scope : ReductionScope) (tgSize simdWidth : Nat) : Nat :=
  match scope with | .threadLevel => tgSize | .simdgroupLevel => simdgroupsFor tgSize simdWidth

def activeWrittenSlots (cfg : PartialTgRedConfig) : Nat :=
  slotsFor cfg.scope cfg.actualTgSize cfg.simdWidth

def dispatchSlots (cfg : PartialTgRedConfig) : Nat :=
  slotsFor cfg.scope cfg.dispatchTgSize cfg.simdWidth

structure PartialTgRedWitness where
  kernel : String
  scope : ReductionScope
  uninitSlot : Nat
  writtenSlots : Nat
  readSlots : Nat
  dispatchSlots : Nat
  deriving Repr, DecidableEq, Inhabited

def verifyPartialTgRedWitness (cfg : PartialTgRedConfig) : Option PartialTgRedWitness :=
  if cfg.zeroInitTail then none else
  let written := activeWrittenSlots cfg
  let dispatched := dispatchSlots cfg
  if written < dispatched && written < cfg.readSlots then
    some { kernel := cfg.kernel, scope := cfg.scope, uninitSlot := written,
           writtenSlots := written, readSlots := cfg.readSlots, dispatchSlots := dispatched }
  else none

theorem partialTgRed_witness_uninit (cfg : PartialTgRedConfig) (w : PartialTgRedWitness)
    (h : verifyPartialTgRedWitness cfg = some w) :
    cfg.zeroInitTail = false ∧ w.writtenSlots = activeWrittenSlots cfg ∧
    w.dispatchSlots = dispatchSlots cfg ∧ w.writtenSlots < w.dispatchSlots ∧
    w.writtenSlots ≤ w.uninitSlot ∧ w.uninitSlot < cfg.readSlots := by
  unfold verifyPartialTgRedWitness at h
  cases hz : cfg.zeroInitTail <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
  · split at h
    · rename_i hcond; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨rfl, rfl, rfl, hcond.1, Nat.le_refl _, hcond.2⟩
    · cases h
  · cases h

theorem zeroInitTail_never_uninit (cfg : PartialTgRedConfig) (hInit : cfg.zeroInitTail = true) :
    verifyPartialTgRedWitness cfg = none := by
  simp [verifyPartialTgRedWitness, hInit]

private theorem simdgroupsFor_mono (a b w : Nat) (h : a ≤ b) :
    simdgroupsFor a w ≤ simdgroupsFor b w := by
  unfold simdgroupsFor; split
  · exact Nat.le_refl 0
  · exact Nat.div_le_div_right (by omega)

theorem fullTg_never_partial_uninit (cfg : PartialTgRedConfig)
    (hFull : cfg.dispatchTgSize ≤ cfg.actualTgSize) :
    verifyPartialTgRedWitness cfg = none := by
  unfold verifyPartialTgRedWitness; split
  · rfl
  · have hge : dispatchSlots cfg ≤ activeWrittenSlots cfg := by
      cases hs : cfg.scope <;> simp [dispatchSlots, activeWrittenSlots, slotsFor, hs, hFull, simdgroupsFor_mono]
    simp [show ¬ (activeWrittenSlots cfg < dispatchSlots cfg) by omega]

end AIRLean.Check.PartialTgReduction
