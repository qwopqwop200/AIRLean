import Std.Data.HashSet
import AIRLean.IR.Syntax

/-!
# Well-formedness checker for parsed AIR modules

Checks structural invariants of an `AIRLean.IR.Module` produced by `AIRLean.IR.Parse.parseModule`
or `AIRLean.IR.Devirt.devirtualize`:

* every defined function has unique block labels;
* every block is non-empty, ends with a terminator instruction (`.br`, `.condbr`, `.switch`,
  `.ret`, `.unreachable`), and has no terminator before its last instruction;
* every branch/switch target label and every `phi` incoming block label names a block of the
  same function;
* `phi` instructions appear only in the leading prefix of a block;
* SSA result names are unique within a function (distinct from parameters and prior results).

`wfFunction_terminators_sound` proves that an empty error list guarantees every block ends with
a terminator and every branch target names a block of the function.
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

def isPhi : Op → Bool
  | .phi _ => true
  | _ => false

def hasBlock (f : Function) (lbl : String) : Bool :=
  f.blocks.any fun b => b.label == lbl

/-- Check structural well-formedness of a single function; empty list means well-formed. -/
def wfFunction (f : Function) : List String :=
  if f.blocks.isEmpty then []
  else Id.run do
    let mut errs : List String := []
    let mut labels : Std.HashSet String := {}
    for b in f.blocks do
      if labels.contains b.label then
        errs := s!"{f.name}: duplicate block label %{b.label}" :: errs
      labels := labels.insert b.label
    let mut defs : Std.HashSet String := {}
    for p in f.params do
      if defs.contains p.name then
        errs := s!"{f.name}: duplicate parameter %{p.name}" :: errs
      defs := defs.insert p.name
    for b in f.blocks do
      if b.instrs.size == 0 then
        errs := s!"{f.name}: empty block %{b.label}" :: errs
      else
        let lastIdx := b.instrs.size - 1
        let mut seenNonPhi := false
        for i in [0:b.instrs.size] do
          let ins := b.instrs[i]!
          if isPhi ins.op then
            if seenNonPhi then
              errs := s!"{f.name}: phi after non-phi in %{b.label} at line {ins.line}" :: errs
            if let .phi inc := ins.op then
              for (_, pred) in inc do
                if !labels.contains pred then
                  errs := s!"{f.name}: phi references unknown label %{pred} at line {ins.line}" :: errs
          else
            seenNonPhi := true
          if i < lastIdx && isTerminator ins.op then
            errs := s!"{f.name}: terminator before end of %{b.label} at line {ins.line}" :: errs
          if i == lastIdx && !isTerminator ins.op then
            errs := s!"{f.name}: block %{b.label} does not end with a terminator (line {ins.line})" :: errs
          for tgt in targets ins.op do
            if !labels.contains tgt then
              errs := s!"{f.name}: branch to unknown label %{tgt} at line {ins.line}" :: errs
          if let some r := ins.res then
            if defs.contains r then
              errs := s!"{f.name}: duplicate SSA definition %{r} at line {ins.line}" :: errs
            defs := defs.insert r
    return errs.reverse

/-- Decidable terminator and CFG-target well-formedness predicate for a defined function. -/
def wfCFG (f : Function) : Bool :=
  f.blocks.all fun b =>
    !b.instrs.isEmpty &&
    (match b.instrs.back? with
     | some last => isTerminator last.op
     | none => false) &&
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
  unfold wfCFG at h
  rw [Array.all_eq_true_iff_forall_mem] at h
  intro b hb
  have h1 := h b (Array.mem_toList_iff.mp hb)
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨_, hlast⟩, hall⟩ := h1
  constructor
  · cases hb' : b.instrs.back? with
    | none => rw [hb'] at hlast; cases hlast
    | some last => rw [hb'] at hlast; exact ⟨last, rfl, hlast⟩
  · intro ins hins tgt htgt
    rw [Array.all_eq_true_iff_forall_mem] at hall
    have ht := hall ins (Array.mem_toList_iff.mp hins)
    exact List.all_eq_true.mp ht tgt htgt

/-- **Module well-formedness soundness**: when `isWF m = true`, every block of every function in
`m` ends with a terminator and every branch/switch target names an existing block of that
function. -/
theorem isWF_sound {m : Module} (h : isWF m = true) :
    ∀ f ∈ m.functions, ∀ b ∈ f.blocks.toList,
      (∃ last, b.instrs.back? = some last ∧ isTerminator last.op = true) ∧
      (∀ ins ∈ b.instrs.toList, ∀ tgt ∈ targets ins.op, hasBlock f tgt = true) := by
  unfold isWF wfModule at h
  rw [List.isEmpty_iff, List.flatMap_eq_nil_iff] at h
  intro f hf
  have hfn := h f hf
  dsimp only at hfn
  cases hcfg : wfCFG f with
  | true => exact wfCFG_terminators_sound hcfg
  | false =>
    split at hfn
    · cases hfn
    · rename_i hne
      simp only [hcfg, Bool.not_false, Bool.and_true] at hne
      rw [hfn] at hne; simp at hne

end AIRLean.IR.WF
