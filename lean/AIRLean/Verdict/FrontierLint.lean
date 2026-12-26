import Std.Data.HashSet
import AIRLean.IR.Parse
import AIRLean.IR.Dump

/-! # Static `SUSPECT`-Only Frontier Queue Overflow Linter (`AIRLean.Verdict.FrontierLint`) -/

namespace AIRLean.Verdict.FrontierLint
open AIRLean.IR

inductive LintTier where
  | suspect | definite
  deriving Repr, DecidableEq

structure FrontierLead where
  kind : String := "frontier-queue-atomic-overflow"
  tier : LintTier := .suspect
  function : String
  atomicLine : Nat
  storeLine : Nat
  slotReg : String
  deriving Repr, DecidableEq

def isAtomicFetchAddCall (name : String) : Bool :=
  (name.startsWith "air.atomic." &&
    ((name.splitOn "fetch_add").length > 1 || (name.splitOn "fetch.add").length > 1)) ||
  name == "atomic_fetch_add_explicit"

def isAtomicFetchAddOp : Op → Bool
  | .atomicrmw .add _ _ _ => true
  | .call name _ _ _ => isAtomicFetchAddCall name
  | _ => false

def usesAny (regs : Std.HashSet String) : Value → Bool
  | .local n _ => regs.contains n
  | _ => false

def ptrAddrSpace? (v : Value) : Option AddrSpace :=
  match Dump.valTy v with | .ptr _ as => some as | _ => none

def allInstrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)

def propagateDerivedOnce (instrs : List Instr) (regs : Std.HashSet String) : Std.HashSet String :=
  instrs.foldl (fun acc ins =>
    match ins.res with
    | none => acc
    | some d =>
      if acc.contains d then acc
      else
        let derived := match ins.op with
          | .cast _ a _ | .freeze a => usesAny acc a
          | .bin _ a b => usesAny acc a || usesAny acc b
          | .gep _ b idxs => usesAny acc b || idxs.any (usesAny acc)
          | .select _ t f => usesAny acc t || usesAny acc f
          | .phi incoming => incoming.any (usesAny acc ·.1)
          | _ => false
        if derived then acc.insert d else acc) regs

def propagateDerivedGo (instrs : List Instr) : Nat → Std.HashSet String → Std.HashSet String
  | 0, regs => regs
  | fuel + 1, regs =>
    let regs' := propagateDerivedOnce instrs regs
    if regs'.size == regs.size then regs else propagateDerivedGo instrs fuel regs'

def hasBoundsGuard (instrs : List Instr) (derived : Std.HashSet String) : Bool :=
  instrs.any fun ins => match ins.op with | .icmp _ a b => usesAny derived a || usesAny derived b | _ => false

def findGuardedStores (instrs : List Instr) (derived : Std.HashSet String) : List Nat :=
  instrs.filterMap fun ins => match ins.op with
    | .store _ ptr _ =>
      let isDevice := match ptrAddrSpace? ptr with | some 1 | none => true | some _ => false
      if isDevice && usesAny derived ptr then some ins.line else none
    | _ => none

def lintFunction (f : Function) : List FrontierLead :=
  let instrs := allInstrs f
  instrs.flatMap fun ins =>
    if !isAtomicFetchAddOp ins.op then []
    else match ins.res with
    | none => []
    | some slotReg =>
      let derived := propagateDerivedGo instrs (instrs.length + 1) (({} : Std.HashSet String).insert slotReg)
      if hasBoundsGuard instrs derived then []
      else (findGuardedStores instrs derived).map fun stLine =>
        { kind := "frontier-queue-atomic-overflow", tier := .suspect, function := f.name,
          atomicLine := ins.line, storeLine := stLine, slotReg }

def lintModule (m : Module) : List FrontierLead := m.functions.flatMap lintFunction

def lintText (irText : String) : Except String (List FrontierLead) :=
  match Parse.parseModule irText.toUTF8 with
  | .ok m => .ok (lintModule m)
  | .error e => .error (reprStr e)

/-! ## Zero-FP Tier Soundness Theorem -/

private theorem lintFunction_all_suspect (f : Function) (lead : FrontierLead)
    (h : lead ∈ lintFunction f) :
    lead.tier = .suspect ∧ lead.kind = "frontier-queue-atomic-overflow" := by
  simp only [lintFunction, List.mem_flatMap] at h
  obtain ⟨ins, _, hins⟩ := h
  split at hins; · simp at hins
  cases hdst : ins.res <;> simp only [hdst] at hins
  · simp at hins
  · split at hins
    · simp at hins
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hins; exact ⟨rfl, rfl⟩

theorem frontierLint_never_definite (m : Module) (lead : FrontierLead)
    (h : lead ∈ lintModule m) :
    lead.tier ≠ .definite ∧ lead.tier = .suspect ∧ lead.kind = "frontier-queue-atomic-overflow" := by
  obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp h
  obtain ⟨ht, hk⟩ := lintFunction_all_suspect f lead hf
  exact ⟨by simp [ht], ht, hk⟩

end AIRLean.Verdict.FrontierLint
