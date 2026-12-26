import AIRLean.IR.Syntax

/-! # Dual-Mode (`-ffast-math` vs `-fno-fast-math`) Silent Guard Elision Verifier -/

namespace AIRLean.Verdict.FastMathElision
open AIRLean.IR

inductive CompileMathMode where
  | strictIEEE | fastMath
  deriving Repr, DecidableEq, Inhabited

inductive GuardKind where
  | isnanCheck | isinfCheck | isfiniteCheck | signedZeroCheck | absPosCheck
  deriving Repr, DecidableEq, Inhabited

inductive FoldedResult where
  | preserved | foldedFalse | foldedTrue
  deriving Repr, DecidableEq, Inhabited

structure FcmpSite where
  fnName : String
  line : Nat
  pred : FCmp
  flags : Flags := []
  guardKind : GuardKind
  selfCompare : Bool := false
  folded : FoldedResult := .preserved
  deriving Repr, DecidableEq, Inhabited

structure MathSummary where
  mode : CompileMathMode
  sites : List FcmpSite
  deriving Repr, DecidableEq, Inhabited

structure ElisionFinding where
  fnName : String
  line : Nat
  guardKind : GuardKind
  strictPred : FCmp
  reason : String
  isDefinite : Bool
  deriving Repr, DecidableEq, Inhabited

def hasNoNaN (flags : Flags) : Bool := flags.contains "nnan" || flags.contains "fast"
def hasNoInf (flags : Flags) : Bool := flags.contains "ninf" || flags.contains "fast"
def hasNoSignedZeros (flags : Flags) : Bool := flags.contains "nsz" || flags.contains "fast"
def isStrictFlags (flags : Flags) : Bool := !hasNoNaN flags && !hasNoInf flags && !hasNoSignedZeros flags

def isElidedByFastMath (s : FcmpSite) : Bool :=
  match s.guardKind with
  | .isnanCheck => s.folded == .foldedFalse || (hasNoNaN s.flags && (s.pred == .uno || s.pred == .une) && s.selfCompare)
  | .isfiniteCheck => s.folded == .foldedTrue || (hasNoNaN s.flags && hasNoInf s.flags && (s.pred == .ord || s.pred == .oeq))
  | .isinfCheck => s.folded == .foldedFalse || hasNoInf s.flags
  | .signedZeroCheck => s.folded != .preserved || hasNoSignedZeros s.flags
  | .absPosCheck => s.folded == .foldedTrue || hasNoNaN s.flags

def sameLocal : Value → Value → Bool
  | .local n1 _, .local n2 _ => n1 == n2
  | _, _ => false

def isFloatZeroLit : Value → Bool
  | .zero (.float _) => true
  | .float (.float .float) bits => (bits &&& 0x7FFFFFFF) == 0
  | .float (.float .half) bits | .float (.float .bfloat) bits => (bits &&& 0x7FFF) == 0
  | .float (.float .double) bits => (bits &&& 0x7FFFFFFFFFFFFFFF) == 0
  | _ => false

def classifyFcmpInstr (fnName : String) (i : Instr) : Option FcmpSite :=
  match i.op with
  | .fcmp p a b =>
    let selfCmp := sameLocal a b
    let mk (guardKind : GuardKind) (selfCompare : Bool) : Option FcmpSite :=
      some { fnName, line := i.line, pred := p, flags := i.flags, guardKind, selfCompare, folded := .preserved }
    if selfCmp && (p == .uno || p == .une) then mk .isnanCheck true
    else if selfCmp && (p == .ord || p == .oeq) then mk .isfiniteCheck true
    else if p == .uno then mk .isnanCheck false
    else if p == .ord then mk .isfiniteCheck false
    else if (p == .oeq || p == .une) && (isFloatZeroLit a || isFloatZeroLit b) && hasNoSignedZeros i.flags then
      mk .signedZeroCheck false
    else none
  | _ => none

def extractMathSummary (m : Module) (mode : CompileMathMode) : MathSummary :=
  { mode, sites := m.functions.flatMap fun f =>
      f.blocks.toList.flatMap fun blk => blk.instrs.toList.filterMap (classifyFcmpInstr f.name) }

def sameSiteKey (a b : FcmpSite) : Bool :=
  a.fnName == b.fnName && a.line == b.line && a.guardKind == b.guardKind

def elisionReason : GuardKind → String
  | .isnanCheck => "isnan guard silently folded to false under -ffast-math (nnan)"
  | .isinfCheck => "isinf guard silently folded to false under -ffast-math (ninf)"
  | .isfiniteCheck => "isfinite guard silently folded to true under -ffast-math (nnan/ninf)"
  | .signedZeroCheck => "signed-zero (-0.0) distinction elided under -ffast-math (nsz)"
  | .absPosCheck => "0 < abs(NaN) guard silently folded to true under -ffast-math (nnan)"

def checkFastMathElision (strictSum fastSum : MathSummary) : List ElisionFinding :=
  if strictSum.mode != .strictIEEE || fastSum.mode != .fastMath then []
  else strictSum.sites.filterMap fun s =>
    if s.folded == .preserved && isStrictFlags s.flags &&
        (fastSum.sites.filter (sameSiteKey s)).all isElidedByFastMath then
      some { fnName := s.fnName, line := s.line, guardKind := s.guardKind,
             strictPred := s.pred, reason := elisionReason s.guardKind, isDefinite := true }
    else none

/-! ## Proved Soundness Theorems -/

theorem strict_site_not_elided (s : FcmpSite)
    (hPres : s.folded = .preserved) (hStrict : isStrictFlags s.flags = true) :
    isElidedByFastMath s = false := by
  simp only [isStrictFlags, Bool.and_eq_true, Bool.not_eq_true'] at hStrict
  unfold isElidedByFastMath; cases s.guardKind <;> simp_all

theorem strict_mode_never_elides (strictSum other : MathSummary)
    (hOther : other.mode = .strictIEEE) :
    checkFastMathElision strictSum other = [] := by
  simp [checkFastMathElision, hOther]

theorem checkFastMathElision_definite_sound (strictSum fastSum : MathSummary)
    (e : ElisionFinding) (h : e ∈ checkFastMathElision strictSum fastSum) :
    strictSum.mode = .strictIEEE ∧
    fastSum.mode = .fastMath ∧
    e.isDefinite = true ∧
    ∃ s ∈ strictSum.sites,
      s.fnName = e.fnName ∧
      s.line = e.line ∧
      s.guardKind = e.guardKind ∧
      s.pred = e.strictPred ∧
      s.folded = .preserved ∧
      isStrictFlags s.flags = true ∧
      (∀ f ∈ fastSum.sites, sameSiteKey s f = true → isElidedByFastMath f = true) := by
  unfold checkFastMathElision at h; split at h
  · simp at h
  · rename_i hmode
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hmode
    obtain ⟨s, hsMem, hsSome⟩ := List.mem_filterMap.mp h
    split at hsSome
    · rename_i hcond; cases hsSome
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_filter] at hcond
      exact ⟨hmode.1, hmode.2, rfl, s, hsMem, rfl, rfl, rfl, rfl, hcond.1.1, hcond.1.2,
        fun f hf hk => hcond.2 f ⟨hf, hk⟩⟩
    · cases hsSome

end AIRLean.Verdict.FastMathElision
