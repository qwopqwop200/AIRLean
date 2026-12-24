import AIRLean.IR.Syntax
import AIRLean.Symb.PartialTg

/-!
# Partial-Threadgroup Reduction Uninitialized-Tail Analyzer & Witness Verifier

Detects and verifies uninitialized threadgroup (`addrspace(3)`) reduction tails that occur when a
non-uniform edge threadgroup executes with `actual_tg_size < dispatch_tg_size` or
`actual_simdgroups < dispatch_simdgroups` without zero-initializing inactive scratchpad slots.

Contains two components:
1. **Static AIR lead finder (`findPartialTgRedLeads`)**: identifies functions in an `AIRLean.IR.Module`
   that store to threadgroup memory (`addrspace(3)`), execute a threadgroup barrier (`air.wg.barrier`),
   and subsequently load from threadgroup memory (`addrspace(3)`).
2. **Witness verifier (`verifyPartialTgRedWitness`)**: given concrete dispatch and edge-threadgroup
   dimensions, produces an exact uninitialized scratchpad slot index witness (`uninitSlot`) that is
   not written by any active thread/SIMD-group yet is read by the post-barrier reduction.

## Proved Theorems
* `partialTgRed_lead_sound`: every static lead points to a function in the module containing a
  threadgroup store, a threadgroup barrier, and a post-barrier threadgroup load.
* `partialTgRed_witness_uninit`: every witness proves `zeroInitTail = false`, a strictly partial
  active count (`writtenSlots < dispatchSlots`), and an exact uninitialized read slot
  (`writtenSlots ≤ uninitSlot < readSlots`).
* `zeroInitTail_never_uninit`: explicit tail zero-initialization eliminates the uninitialized read.
* `fullTg_never_partial_uninit`: a full threadgroup (`actualTgSize ≥ dispatchTgSize`) never triggers
  a partial-TG reduction tail witness.
-/

namespace AIRLean.Check.PartialTgReduction
open AIRLean.IR

/-- Whether the reduction writes scratchpad slots per thread or per SIMD-group. -/
inductive ReductionScope where
  | threadLevel
  | simdgroupLevel
  deriving Repr, DecidableEq, Inhabited

/-- Static lead for a potential partial-threadgroup reduction tail bug. -/
structure PartialTgRedLead where
  fnName : String
  storeLine : Nat
  barrierLine : Nat
  loadLine : Nat
  deriving Repr, DecidableEq, Inhabited

/-- True iff `v` has pointer type in threadgroup address space (`addrspace(3)`). -/
def isTgPtr : Value → Bool
  | .local _ (.ptr _ 3) | .global _ (.ptr _ 3) | .null (.ptr _ 3)
  | .undef (.ptr _ 3) | .poison (.ptr _ 3) | .zero (.ptr _ 3)
  | .cexpr (.ptr _ 3) _ => true
  | _ => false

/-- True iff `i` stores to threadgroup memory (`addrspace(3)`). -/
def isTgStore (i : Instr) : Bool :=
  match i.op with
  | .store _ ptr _ => isTgPtr ptr
  | _ => false

/-- True iff `i` loads from threadgroup memory (`addrspace(3)`). -/
def isTgLoad (i : Instr) : Bool :=
  match i.op with
  | .load _ ptr _ => isTgPtr ptr
  | _ => false

/-- True iff `i` calls a threadgroup barrier (`air.wg.barrier`). -/
def isTgBarrier (i : Instr) : Bool :=
  match i.op with
  | .call callee _ _ _ => callee == "air.wg.barrier"
  | _ => false

/-- All instructions of a function in program order. -/
def fnInstrs (f : Function) : List Instr :=
  f.blocks.toList.flatMap (·.instrs.toList)

/-- Scan state tracking the first TG store and subsequent TG barrier before a TG load. -/
structure ScanSt where
  storeLine : Option Nat := none
  barrierLine : Option Nat := none
  leads : List PartialTgRedLead := []
  deriving Repr, DecidableEq, Inhabited

/-- Advance the static reduction-pattern scan by one instruction. -/
def scanStep (fnName : String) (s : ScanSt) (i : Instr) : ScanSt :=
  if isTgStore i then
    { s with storeLine := s.storeLine.orElse fun _ => some i.line }
  else if isTgBarrier i then
    match s.storeLine with
    | some _ => { s with barrierLine := s.barrierLine.orElse fun _ => some i.line }
    | none => s
  else if isTgLoad i then
    match s.storeLine, s.barrierLine with
    | some sl, some bl =>
      { s with leads := { fnName, storeLine := sl, barrierLine := bl, loadLine := i.line } :: s.leads }
    | _, _ => s
  else
    s

/-- Find static partial-TG reduction leads in a single function. -/
def findFnLeads (f : Function) : List PartialTgRedLead :=
  ((fnInstrs f).foldl (scanStep f.name) {}).leads.reverse

/-- Find static partial-TG reduction leads across all functions of an AIR `Module`. -/
def findPartialTgRedLeads (m : Module) : List PartialTgRedLead :=
  m.functions.flatMap findFnLeads

/-! ## Static Analyzer Soundness Proof -/

/-- Semantic invariant of `scanStep` over instruction list `xs`. -/
def ScanInv (fnName : String) (xs : List Instr) (s : ScanSt) : Prop :=
  (∀ sl, s.storeLine = some sl → ∃ i ∈ xs, i.line = sl ∧ isTgStore i = true) ∧
  (∀ bl, s.barrierLine = some bl → ∃ i ∈ xs, i.line = bl ∧ isTgBarrier i = true) ∧
  (∀ lead ∈ s.leads,
    lead.fnName = fnName ∧
    (∃ i ∈ xs, i.line = lead.storeLine ∧ isTgStore i = true) ∧
    (∃ j ∈ xs, j.line = lead.barrierLine ∧ isTgBarrier j = true) ∧
    (∃ k ∈ xs, k.line = lead.loadLine ∧ isTgLoad k = true))

private theorem scanStep_inv (fnName : String) (xs : List Instr) (s : ScanSt) (i : Instr)
    (hInv : ScanInv fnName xs s) (hi : i ∈ xs) :
    ScanInv fnName xs (scanStep fnName s i) := by
  obtain ⟨hS, hB, hL⟩ := hInv
  unfold scanStep
  split
  · rename_i hStore
    refine ⟨?_, hB, hL⟩
    intro sl hsl
    cases hprev : s.storeLine with
    | some prev =>
      simp only [hprev, Option.orElse_some, Option.some.injEq] at hsl
      subst hsl
      exact hS prev hprev
    | none =>
      simp only [hprev, Option.orElse_none, Option.some.injEq] at hsl
      subst hsl
      exact ⟨i, hi, rfl, hStore⟩
  · split
    · rename_i _ hBar
      cases hprevS : s.storeLine with
      | none => exact ⟨hS, hB, hL⟩
      | some sl =>
        simp only
        refine ⟨?_, ?_, hL⟩
        · intro sl' hsl'
          exact hS sl' (by simpa [hprevS] using hsl')
        · intro bl hbl
          cases hprevB : s.barrierLine with
          | some prev =>
            simp only [hprevB, Option.orElse_some, Option.some.injEq] at hbl
            subst hbl
            exact hB prev hprevB
          | none =>
            simp only [hprevB, Option.orElse_none, Option.some.injEq] at hbl
            subst hbl
            exact ⟨i, hi, rfl, hBar⟩
    · split
      · rename_i _ _ hLoad
        cases hprevS : s.storeLine with
        | none => exact ⟨hS, hB, hL⟩
        | some sl =>
          cases hprevB : s.barrierLine with
          | none => exact ⟨hS, hB, hL⟩
          | some bl =>
            simp only
            refine ⟨?_, ?_, ?_⟩
            · intro sl' hsl'
              exact hS sl' (by simpa [hprevS] using hsl')
            · intro bl' hbl'
              exact hB bl' (by simpa [hprevB] using hbl')
            · intro lead hmem
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | htail
              · exact ⟨rfl, hS sl hprevS, hB bl hprevB, ⟨i, hi, rfl, hLoad⟩⟩
              · exact hL lead htail
      · exact ⟨hS, hB, hL⟩

private theorem scanFold_inv (fnName : String) (xs : List Instr) :
    ∀ (ys : List Instr) (s : ScanSt),
      (∀ i ∈ ys, i ∈ xs) → ScanInv fnName xs s →
      ScanInv fnName xs (ys.foldl (scanStep fnName) s)
  | [], _, _, h => h
  | y :: ys, s, hsub, h => by
    simp only [List.foldl_cons]
    exact scanFold_inv fnName xs ys (scanStep fnName s y)
      (fun i hi => hsub i (List.mem_cons_of_mem _ hi))
      (scanStep_inv fnName xs s y h (hsub y List.mem_cons_self))

/-- Soundness of the static partial-TG reduction lead analyzer: every lead belongs to a function
in `m` containing a genuine `addrspace(3)` store, `air.wg.barrier`, and `addrspace(3)` load. -/
theorem partialTgRed_lead_sound (m : Module) (lead : PartialTgRedLead)
    (h : lead ∈ findPartialTgRedLeads m) :
    ∃ fn ∈ m.functions,
      lead.fnName = fn.name ∧
      (∃ i ∈ fnInstrs fn, i.line = lead.storeLine ∧ isTgStore i = true) ∧
      (∃ j ∈ fnInstrs fn, j.line = lead.barrierLine ∧ isTgBarrier j = true) ∧
      (∃ k ∈ fnInstrs fn, k.line = lead.loadLine ∧ isTgLoad k = true) := by
  unfold findPartialTgRedLeads at h
  rw [List.mem_flatMap] at h
  obtain ⟨fn, hfn, hlead⟩ := h
  unfold findFnLeads at hlead
  have hinv := scanFold_inv fn.name (fnInstrs fn) (fnInstrs fn) {} (fun _ hi => hi)
    ⟨(by intro _ hc; cases hc), (by intro _ hc; cases hc), (by intro _ hm; cases hm)⟩
  exact ⟨fn, hfn, hinv.2.2 lead (List.mem_reverse.mp hlead)⟩

/-! ## Witness Verifier for Uninitialized Reduction Tails -/

/-- Number of SIMD-groups covering `threads` threads with SIMD width `simdWidth` (`ceil(threads / simdWidth)`). -/
def simdgroupsFor (threads simdWidth : Nat) : Nat :=
  if simdWidth == 0 then 0 else (threads + simdWidth - 1) / simdWidth

/-- Configuration of a threadgroup reduction launch on a (potentially partial) edge threadgroup. -/
structure PartialTgRedConfig where
  kernel : String
  scope : ReductionScope
  dispatchTgSize : Nat
  actualTgSize : Nat
  simdWidth : Nat := 32
  readSlots : Nat
  zeroInitTail : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Number of scratchpad slots actually written by active threads/SIMD-groups in the edge TG. -/
def activeWrittenSlots (cfg : PartialTgRedConfig) : Nat :=
  match cfg.scope with
  | .threadLevel => cfg.actualTgSize
  | .simdgroupLevel => simdgroupsFor cfg.actualTgSize cfg.simdWidth

/-- Number of scratchpad slots corresponding to a full dispatched threadgroup. -/
def dispatchSlots (cfg : PartialTgRedConfig) : Nat :=
  match cfg.scope with
  | .threadLevel => cfg.dispatchTgSize
  | .simdgroupLevel => simdgroupsFor cfg.dispatchTgSize cfg.simdWidth

/-- Concrete witness of an uninitialized scratchpad slot read during reduction. -/
structure PartialTgRedWitness where
  kernel : String
  scope : ReductionScope
  uninitSlot : Nat
  writtenSlots : Nat
  readSlots : Nat
  dispatchSlots : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Decidable verifier for uninitialized partial-threadgroup reduction tails. -/
def verifyPartialTgRedWitness (cfg : PartialTgRedConfig) : Option PartialTgRedWitness :=
  if cfg.zeroInitTail then
    none
  else
    let written := activeWrittenSlots cfg
    let dispatched := dispatchSlots cfg
    if written < dispatched && written < cfg.readSlots then
      some {
        kernel := cfg.kernel
        scope := cfg.scope
        uninitSlot := written
        writtenSlots := written
        readSlots := cfg.readSlots
        dispatchSlots := dispatched
      }
    else
      none

/-- Soundness of `verifyPartialTgRedWitness`: any returned witness proves that tail slots were not
zero-initialized, the edge threadgroup is strictly partial (`writtenSlots < dispatchSlots`), and
`uninitSlot` lies strictly outside `[0, writtenSlots)` yet strictly inside `[0, readSlots)`. -/
theorem partialTgRed_witness_uninit (cfg : PartialTgRedConfig) (w : PartialTgRedWitness)
    (h : verifyPartialTgRedWitness cfg = some w) :
    cfg.zeroInitTail = false ∧
    w.writtenSlots = activeWrittenSlots cfg ∧
    w.dispatchSlots = dispatchSlots cfg ∧
    w.writtenSlots < w.dispatchSlots ∧
    w.writtenSlots ≤ w.uninitSlot ∧
    w.uninitSlot < cfg.readSlots := by
  unfold verifyPartialTgRedWitness at h
  cases hz : cfg.zeroInitTail with
  | true => simp [hz] at h
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hcond
      injection h with hw
      subst hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨rfl, rfl, rfl, hcond.1, Nat.le_refl _, hcond.2⟩
    · cases h

/-- Zero-FP guard: explicit zero-initialization of tail slots prevents uninitialized reads. -/
theorem zeroInitTail_never_uninit (cfg : PartialTgRedConfig) (hInit : cfg.zeroInitTail = true) :
    verifyPartialTgRedWitness cfg = none := by
  simp [verifyPartialTgRedWitness, hInit]

private theorem simdgroupsFor_mono (a b w : Nat) (h : a ≤ b) :
    simdgroupsFor a w ≤ simdgroupsFor b w := by
  unfold simdgroupsFor
  split
  · exact Nat.le_refl 0
  · apply Nat.div_le_div_right
    omega

/-- Zero-FP guard: a full threadgroup (`actualTgSize ≥ dispatchTgSize`) never triggers a
partial-TG reduction uninitialized-tail witness. -/
theorem fullTg_never_partial_uninit (cfg : PartialTgRedConfig)
    (hFull : cfg.dispatchTgSize ≤ cfg.actualTgSize) :
    verifyPartialTgRedWitness cfg = none := by
  unfold verifyPartialTgRedWitness
  split
  · rfl
  · have hge : dispatchSlots cfg ≤ activeWrittenSlots cfg := by
      unfold dispatchSlots activeWrittenSlots
      cases cfg.scope with
      | threadLevel => exact hFull
      | simdgroupLevel => exact simdgroupsFor_mono cfg.dispatchTgSize cfg.actualTgSize cfg.simdWidth hFull
    have hnot : ¬ (activeWrittenSlots cfg < dispatchSlots cfg) := by omega
    simp [hnot]

end AIRLean.Check.PartialTgReduction
