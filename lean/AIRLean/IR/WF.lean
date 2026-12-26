import Std.Data.HashSet
import AIRLean.IR.Syntax

/-!
# Well-formedness checker for parsed AIR modules
-/

namespace AIRLean.IR.WF
open AIRLean.IR

def isTerminator : Op → Bool
  | .br _ | .condbr _ _ _ | .switch _ _ _ | .ret _ | .unreachable => true
  | _ => false

def targets : Op → List String
  | .br t => [t]
  | .condbr _ t f => [t, f]
  | .switch _ d cs => d :: cs.map Prod.snd
  | _ => []

def hasBlock (f : Function) (lbl : String) : Bool :=
  f.blocks.any fun b => b.label == lbl

private def addUnique (s : Std.HashSet String) (errs : List String) (k msg : String) :
    Std.HashSet String × List String :=
  (s.insert k, if s.contains k then msg :: errs else errs)

/-- Check structural well-formedness of a single function; empty list means well-formed. -/
def wfFunction (f : Function) : List String :=
  if f.blocks.isEmpty then []
  else Id.run do
    let mut errs : List String := []
    let mut labels : Std.HashSet String := {}
    let mut defs : Std.HashSet String := {}
    for b in f.blocks do
      (labels, errs) := addUnique labels errs b.label s!"{f.name}: duplicate block label %{b.label}"
    for p in f.params do
      (defs, errs) := addUnique defs errs p.name s!"{f.name}: duplicate parameter %{p.name}"
    for b in f.blocks do
      if b.instrs.size == 0 then errs := s!"{f.name}: empty block %{b.label}" :: errs
      else
        let lastIdx := b.instrs.size - 1
        let mut seenNonPhi := false
        for i in [0:b.instrs.size] do
          let ins := b.instrs[i]!
          match ins.op with
          | .phi inc =>
            if seenNonPhi then errs := s!"{f.name}: phi after non-phi in %{b.label} at line {ins.line}" :: errs
            for (_, pred) in inc do
              if !labels.contains pred then errs := s!"{f.name}: phi references unknown label %{pred} at line {ins.line}" :: errs
          | _ => seenNonPhi := true
          if i < lastIdx && isTerminator ins.op then
            errs := s!"{f.name}: terminator before end of %{b.label} at line {ins.line}" :: errs
          if i == lastIdx && !isTerminator ins.op then
            errs := s!"{f.name}: block %{b.label} does not end with a terminator (line {ins.line})" :: errs
          for tgt in targets ins.op do
            if !labels.contains tgt then errs := s!"{f.name}: branch to unknown label %{tgt} at line {ins.line}" :: errs
          if let some r := ins.res then
            (defs, errs) := addUnique defs errs r s!"{f.name}: duplicate SSA definition %{r} at line {ins.line}"
    return errs.reverse

/-- Decidable terminator and CFG-target well-formedness predicate for a defined function. -/
def wfCFG (f : Function) : Bool :=
  f.blocks.all fun b =>
    b.instrs.back?.any (isTerminator ·.op) &&
    b.instrs.all fun ins => (targets ins.op).all (hasBlock f)

/-- Check structural well-formedness of every function in `m`. -/
def wfModule (m : Module) : List String :=
  m.functions.flatMap fun f =>
    let errs := wfFunction f
    if errs.isEmpty && !wfCFG f then [s!"{f.name}: CFG well-formedness check failed"] else errs

def isWF (m : Module) : Bool := (wfModule m).isEmpty

theorem wfCFG_terminators_sound {f : Function} (h : wfCFG f = true) :
    ∀ b ∈ f.blocks.toList,
      (∃ last, b.instrs.back? = some last ∧ isTerminator last.op = true) ∧
      (∀ ins ∈ b.instrs.toList, ∀ tgt ∈ targets ins.op, hasBlock f tgt = true) := by
  simp only [wfCFG, Array.all_eq_true_iff_forall_mem, Bool.and_eq_true, List.all_eq_true] at h
  intro b hb
  obtain ⟨hlast, hall⟩ := h b (Array.mem_toList_iff.mp hb)
  refine ⟨?_, fun ins hins tgt htgt => hall ins (Array.mem_toList_iff.mp hins) tgt htgt⟩
  cases hb' : b.instrs.back? with
  | none => simp [hb'] at hlast
  | some last => exact ⟨last, rfl, by simpa [hb'] using hlast⟩

/-- **Module well-formedness soundness**: when `isWF m = true`, every block of every function in
`m` ends with a terminator and every branch/switch target names an existing block of that function. -/
theorem isWF_sound {m : Module} (h : isWF m = true) :
    ∀ f ∈ m.functions, ∀ b ∈ f.blocks.toList,
      (∃ last, b.instrs.back? = some last ∧ isTerminator last.op = true) ∧
      (∀ ins ∈ b.instrs.toList, ∀ tgt ∈ targets ins.op, hasBlock f tgt = true) := by
  simp only [isWF, wfModule, List.isEmpty_iff, List.flatMap_eq_nil_iff] at h
  intro f hf; have hfn := h f hf
  cases hcfg : wfCFG f with
  | true => exact wfCFG_terminators_sound hcfg
  | false => simp [hcfg] at hfn; split at hfn <;> simp_all

end AIRLean.IR.WF
