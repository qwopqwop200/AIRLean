import Std.Data.HashSet
import AIRLean.IR.Parse

/-!
# Static `SUSPECT`-Only Frontier Queue Overflow Linter (`AIRLean.Verdict.FrontierLint`)

Scans parsed AIR modules (`AIRLean.IR.Module`) for unguarded `atomic_fetch_add` worklist /
frontier queue appends (`frontier-queue-atomic-overflow`):

* Finds `atomicrmw add` or `air.atomic.*.fetch_add.*` calls whose returned slot index flows
  through integer casts/arithmetic/GEP into a device-memory (`addrspace 1`) store without a
  comparison (`icmp`) checking the slot index against a capacity bound.
* **Strict Zero-FP invariant (`frontierLint_never_definite`)**: because queue capacity may be
  bounded indirectly by input invariants (e.g., graph vertex count ≤ buffer capacity), every
  lead emitted by this static linter is **always `SUSPECT`**, never `DEFINITE`.
-/

namespace AIRLean.Verdict.FrontierLint

open AIRLean.IR

/-- Verdict tier for frontier lint findings (`definite` is never produced by this linter). -/
inductive LintTier where
  | suspect
  | definite
  deriving Repr, DecidableEq

/-- A static lead for an unguarded atomic frontier queue append. -/
structure FrontierLead where
  kind : String := "frontier-queue-atomic-overflow"
  tier : LintTier := .suspect
  function : String
  atomicLine : Nat
  storeLine : Nat
  slotReg : String
  deriving Repr, DecidableEq

/-- Whether a function call name is a Metal atomic fetch-add intrinsic. -/
def isAtomicFetchAddCall (name : String) : Bool :=
  (name.startsWith "air.atomic." &&
    ((name.splitOn "fetch_add").length > 1 || (name.splitOn "fetch.add").length > 1)) ||
  name == "atomic_fetch_add_explicit"

/-- Whether an `Op` is an atomic fetch-add producing a slot index. -/
def isAtomicFetchAddOp : Op → Bool
  | .atomicrmw .add _ _ _ => true
  | .call name _ _ _ => isAtomicFetchAddCall name
  | _ => false

/-- Check whether `v` references a local register in `regs`. -/
def usesAny (regs : Std.HashSet String) : Value → Bool
  | .local n _ => regs.contains n
  | _ => false

/-- Address space of a pointer value, if known. -/
def ptrAddrSpace? : Value → Option AddrSpace
  | .local _ (.ptr _ as) | .global _ (.ptr _ as) | .null (.ptr _ as)
  | .undef (.ptr _ as) | .poison (.ptr _ as) | .zero (.ptr _ as)
  | .cexpr (.ptr _ as) _ => some as
  | _ => none

/-- Collect all instructions of a function in block order. -/
def allInstrs (f : Function) : List Instr :=
  f.blocks.toList.flatMap fun b => b.instrs.toList

/-- One pass of forward def-use propagation from `slotRegs` across integer/GEP instructions. -/
def propagateDerivedOnce (instrs : List Instr) (regs : Std.HashSet String) :
    Std.HashSet String :=
  instrs.foldl
    (fun acc ins =>
      match ins.res with
      | none => acc
      | some d =>
        if acc.contains d then acc
        else
          let derived :=
            match ins.op with
            | .cast _ a _ | .freeze a => usesAny acc a
            | .bin _ a b => usesAny acc a || usesAny acc b
            | .gep _ b idxs => usesAny acc b || idxs.any (usesAny acc)
            | .select _ t f => usesAny acc t || usesAny acc f
            | .phi incoming => incoming.any (fun p => usesAny acc p.1)
            | _ => false
          if derived then acc.insert d else acc)
    regs

/-- Fixed-point propagation of registers derived from a single atomic fetch-add slot index
(bounded by `instrs.length + 1`, total and structurally recursive). -/
def propagateDerivedGo (instrs : List Instr) : Nat → Std.HashSet String → Std.HashSet String
  | 0, regs => regs
  | fuel + 1, regs =>
    let regs' := propagateDerivedOnce instrs regs
    if regs'.size == regs.size then regs else propagateDerivedGo instrs fuel regs'

/-- Whether any `icmp` instruction in `instrs` compares a register in `derived` (serving as
a capacity/bounds guard). -/
def hasBoundsGuard (instrs : List Instr) (derived : Std.HashSet String) : Bool :=
  instrs.any fun ins =>
    match ins.op with
    | .icmp _ a b => usesAny derived a || usesAny derived b
    | _ => false

/-- Find device-memory (`addrspace 1`) stores whose pointer uses a register in `derived`. -/
def findGuardedStores (instrs : List Instr) (derived : Std.HashSet String) : List Nat :=
  instrs.filterMap fun ins =>
    match ins.op with
    | .store _ ptr _ =>
      let isDevice := match ptrAddrSpace? ptr with
        | some 1 => true
        | none => true
        | some _ => false
      if isDevice && usesAny derived ptr then some ins.line else none
    | _ => none

/-- Lint a single AIR function for unguarded `atomic_fetch_add` frontier queue writes.
Every emitted finding has `tier = .suspect` and `kind = "frontier-queue-atomic-overflow"`. -/
def lintFunction (f : Function) : List FrontierLead :=
  let instrs := allInstrs f
  instrs.flatMap fun ins =>
    if isAtomicFetchAddOp ins.op then
      match ins.res with
      | none => []
      | some slotReg =>
        let init : Std.HashSet String := ({} : Std.HashSet String).insert slotReg
        let derived := propagateDerivedGo instrs (instrs.length + 1) init
        if hasBoundsGuard instrs derived then
          []
        else
          (findGuardedStores instrs derived).map fun stLine =>
            { kind := "frontier-queue-atomic-overflow",
              tier := .suspect,
              function := f.name,
              atomicLine := ins.line,
              storeLine := stLine,
              slotReg := slotReg }
    else
      []

/-- Lint every function in a parsed AIR module. -/
def lintModule (m : Module) : List FrontierLead :=
  m.functions.flatMap lintFunction

/-- Parse AIR text with `AIRLean.IR.Parse.parseModule` and run `lintModule`. -/
def lintText (irText : String) : Except String (List FrontierLead) :=
  match Parse.parseModule irText.toUTF8 with
  | .ok m => .ok (lintModule m)
  | .error e => .error (reprStr e)

/-! ## Zero-FP Tier Soundness Theorem -/

private theorem lintFunction_all_suspect (f : Function) (lead : FrontierLead)
    (h : lead ∈ lintFunction f) :
    lead.tier = .suspect ∧ lead.kind = "frontier-queue-atomic-overflow" := by
  unfold lintFunction at h
  rw [List.mem_flatMap] at h
  obtain ⟨ins, _, hins⟩ := h
  split at hins
  · cases hdst : ins.res with
    | none => rw [hdst] at hins; simp at hins
    | some slotReg =>
      rw [hdst] at hins
      dsimp only at hins
      split at hins
      · simp at hins
      · rw [List.mem_map] at hins
        obtain ⟨stLine, _, rfl⟩ := hins
        exact ⟨rfl, rfl⟩
  · simp at hins

/-- **Zero-FP static lint invariant**: `lintModule` NEVER produces a `DEFINITE` finding —
every emitted lead has `tier = .suspect` and `kind = "frontier-queue-atomic-overflow"`. -/
theorem frontierLint_never_definite (m : Module) (lead : FrontierLead)
    (h : lead ∈ lintModule m) :
    lead.tier ≠ .definite ∧ lead.tier = .suspect ∧ lead.kind = "frontier-queue-atomic-overflow" := by
  unfold lintModule at h
  rw [List.mem_flatMap] at h
  obtain ⟨f, _, hf⟩ := h
  obtain ⟨ht, hk⟩ := lintFunction_all_suspect f lead hf
  refine ⟨?_, ht, hk⟩
  rw [ht]
  intro hcontra
  cases hcontra

end AIRLean.Verdict.FrontierLint
