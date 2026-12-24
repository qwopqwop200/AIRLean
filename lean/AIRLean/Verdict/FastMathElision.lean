import AIRLean.IR.Syntax

/-!
# Dual-Mode (`-ffast-math` vs `-fno-fast-math`) Silent `isnan`/`isinf`/`-0.0` Elision Verifier

Compares strict-IEEE (`-fno-fast-math`) and fast-math (`-ffast-math`) AIR summaries of floating-point
predicate guards (`fcmp uno`, `ord`, `oeq`, `une`, signed-zero checks, and `0 < abs(x)` NaN checks)
and detects guards silently folded or elided under `-ffast-math` (`isnan(x) -> false`,
`isfinite(x) -> true`, `0 < abs(NaN) -> true`).

## Proved Theorems
* `strict_mode_never_elides`: comparing a strict-IEEE summary against another strict-IEEE summary
  always returns zero elision findings.
* `checkFastMathElision_definite_sound`: every DEFINITE finding returned by `checkFastMathElision`
  witnesses a preserved strict-IEEE guard site that is either eliminated or elided under `-ffast-math`.
* `strict_site_not_elided`: a preserved site without fast-math flags (`nnan`/`ninf`/`nsz`/`fast`)
  is never classified as elided.
-/

namespace AIRLean.Verdict.FastMathElision
open AIRLean.IR

/-- Compilation floating-point mode of a module summary. -/
inductive CompileMathMode where
  | strictIEEE
  | fastMath
  deriving Repr, DecidableEq, Inhabited

/-- Category of floating-point edge-case guard checked in AIR. -/
inductive GuardKind where
  | isnanCheck
  | isinfCheck
  | isfiniteCheck
  | signedZeroCheck
  | absPosCheck
  deriving Repr, DecidableEq, Inhabited

/-- Optimizer folding outcome observed at a guard site. -/
inductive FoldedResult where
  | preserved
  | foldedFalse
  | foldedTrue
  deriving Repr, DecidableEq, Inhabited

/-- Summary of a floating-point comparison guard site in a function. -/
structure FcmpSite where
  fnName : String
  line : Nat
  pred : FCmp
  flags : Flags := []
  guardKind : GuardKind
  selfCompare : Bool := false
  folded : FoldedResult := .preserved
  deriving Repr, DecidableEq, Inhabited

/-- Module-level summary of floating-point guard sites under a given `CompileMathMode`. -/
structure MathSummary where
  mode : CompileMathMode
  sites : List FcmpSite
  deriving Repr, DecidableEq, Inhabited

/-- Reported fast-math guard elision finding. -/
structure ElisionFinding where
  fnName : String
  line : Nat
  guardKind : GuardKind
  strictPred : FCmp
  reason : String
  isDefinite : Bool
  deriving Repr, DecidableEq, Inhabited

/-- True when `flags` carries LLVM `nnan` or `fast`. -/
def hasNoNaN (flags : Flags) : Bool :=
  flags.contains "nnan" || flags.contains "fast"

/-- True when `flags` carries LLVM `ninf` or `fast`. -/
def hasNoInf (flags : Flags) : Bool :=
  flags.contains "ninf" || flags.contains "fast"

/-- True when `flags` carries LLVM `nsz` or `fast`. -/
def hasNoSignedZeros (flags : Flags) : Bool :=
  flags.contains "nsz" || flags.contains "fast"

/-- True when `flags` contains none of the elision-enabling fast-math flags. -/
def isStrictFlags (flags : Flags) : Bool :=
  !hasNoNaN flags && !hasNoInf flags && !hasNoSignedZeros flags

/-- Whether a guard site is unconditionally folded or elided by fast-math flags. -/
def isElidedByFastMath (s : FcmpSite) : Bool :=
  match s.guardKind with
  | .isnanCheck =>
    s.folded == .foldedFalse ||
      (hasNoNaN s.flags && (s.pred == .uno || s.pred == .une) && s.selfCompare)
  | .isfiniteCheck =>
    s.folded == .foldedTrue ||
      (hasNoNaN s.flags && hasNoInf s.flags && (s.pred == .ord || s.pred == .oeq))
  | .isinfCheck =>
    s.folded == .foldedFalse || hasNoInf s.flags
  | .signedZeroCheck =>
    s.folded != .preserved || hasNoSignedZeros s.flags
  | .absPosCheck =>
    s.folded == .foldedTrue || hasNoNaN s.flags

/-- True when two IR values refer to the same local SSA register. -/
def sameLocal (a b : Value) : Bool :=
  match a, b with
  | .local n1 _, .local n2 _ => n1 == n2
  | _, _ => false

/-- True when an IR value is a floating-point zero literal (`0.0`, `-0.0`, or `zeroinitializer`). -/
def isFloatZeroLit : Value → Bool
  | .zero (.float _) => true
  | .float (.float .float) bits => (bits &&& 0x7FFFFFFF) == 0
  | .float (.float .half) bits => (bits &&& 0x7FFF) == 0
  | .float (.float .bfloat) bits => (bits &&& 0x7FFF) == 0
  | .float (.float .double) bits => (bits &&& 0x7FFFFFFFFFFFFFFF) == 0
  | _ => false

/-- Classify an `fcmp` instruction into an `FcmpSite` if it encodes a NaN/Inf/signed-zero guard. -/
def classifyFcmpInstr (fnName : String) (i : Instr) : Option FcmpSite :=
  match i.op with
  | .fcmp p a b =>
    let selfCmp := sameLocal a b
    if selfCmp && (p == .uno || p == .une) then
      some { fnName, line := i.line, pred := p, flags := i.flags,
             guardKind := .isnanCheck, selfCompare := true, folded := .preserved }
    else if selfCmp && (p == .ord || p == .oeq) then
      some { fnName, line := i.line, pred := p, flags := i.flags,
             guardKind := .isfiniteCheck, selfCompare := true, folded := .preserved }
    else if p == .uno then
      some { fnName, line := i.line, pred := p, flags := i.flags,
             guardKind := .isnanCheck, selfCompare := false, folded := .preserved }
    else if p == .ord then
      some { fnName, line := i.line, pred := p, flags := i.flags,
             guardKind := .isfiniteCheck, selfCompare := false, folded := .preserved }
    else if (p == .oeq || p == .une) && (isFloatZeroLit a || isFloatZeroLit b) && hasNoSignedZeros i.flags then
      some { fnName, line := i.line, pred := p, flags := i.flags,
             guardKind := .signedZeroCheck, selfCompare := false, folded := .preserved }
    else
      none
  | _ => none

/-- Extract all guard `FcmpSite`s from a parsed AIR `Module`. -/
def extractMathSummary (m : Module) (mode : CompileMathMode) : MathSummary :=
  let sites := m.functions.flatMap fun f =>
    f.blocks.toList.flatMap fun blk =>
      blk.instrs.toList.filterMap (classifyFcmpInstr f.name)
  { mode, sites }

/-- Check if two sites correspond to the same source guard location and category. -/
def sameSiteKey (a b : FcmpSite) : Bool :=
  a.fnName == b.fnName && a.line == b.line && a.guardKind == b.guardKind

/-- Human-readable elision reason for a guard kind. -/
def elisionReason : GuardKind → String
  | .isnanCheck => "isnan guard silently folded to false under -ffast-math (nnan)"
  | .isinfCheck => "isinf guard silently folded to false under -ffast-math (ninf)"
  | .isfiniteCheck => "isfinite guard silently folded to true under -ffast-math (nnan/ninf)"
  | .signedZeroCheck => "signed-zero (-0.0) distinction elided under -ffast-math (nsz)"
  | .absPosCheck => "0 < abs(NaN) guard silently folded to true under -ffast-math (nnan)"

/-- Dual-mode verifier comparing a strict-IEEE summary against a fast-math summary.
Emits a DEFINITE `ElisionFinding` whenever a preserved strict-IEEE guard (without fast-math flags)
is either completely removed or elided in the fast-math build. -/
def checkFastMathElision (strictSum fastSum : MathSummary) : List ElisionFinding :=
  if strictSum.mode != .strictIEEE || fastSum.mode != .fastMath then
    []
  else
    strictSum.sites.filterMap fun s =>
      if s.folded == .preserved && isStrictFlags s.flags then
        let matching := fastSum.sites.filter (sameSiteKey s)
        if matching.all isElidedByFastMath then
          some {
            fnName := s.fnName
            line := s.line
            guardKind := s.guardKind
            strictPred := s.pred
            reason := elisionReason s.guardKind
            isDefinite := true
          }
        else
          none
      else
        none

/-! ## Proved Soundness Theorems -/

/-- A preserved strict-IEEE site without fast-math flags is never classified as elided. -/
theorem strict_site_not_elided (s : FcmpSite)
    (hPres : s.folded = .preserved) (hStrict : isStrictFlags s.flags = true) :
    isElidedByFastMath s = false := by
  unfold isStrictFlags at hStrict
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hStrict
  rcases hStrict with ⟨⟨hNoNaN, hNoInf⟩, hNoSZ⟩
  unfold isElidedByFastMath
  cases s.guardKind <;> simp [hPres, hNoNaN, hNoInf, hNoSZ]

/-- Strict-IEEE mode never triggers a fast-math elision finding. -/
theorem strict_mode_never_elides (strictSum other : MathSummary)
    (hOther : other.mode = .strictIEEE) :
    checkFastMathElision strictSum other = [] := by
  unfold checkFastMathElision
  simp [hOther]

/-- Soundness of `checkFastMathElision`: every reported finding is DEFINITE, comes from a
strict-vs-fast comparison, and witnesses a preserved strict-IEEE guard site that is elided
(or eliminated entirely) at every matching site in the fast-math summary. -/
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
  unfold checkFastMathElision at h
  split at h
  · simp at h
  · rename_i hmode
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hmode
    rcases hmode with ⟨hStrictMode, hFastMode⟩
    rw [List.mem_filterMap] at h
    obtain ⟨s, hsMem, hsSome⟩ := h
    split at hsSome
    · rename_i hPresStrict
      simp only [Bool.and_eq_true, beq_iff_eq] at hPresStrict
      dsimp +zetaHave only at hsSome
      split at hsSome
      · rename_i hAllElided
        injection hsSome with he
        subst he
        refine ⟨hStrictMode, hFastMode, rfl, s, hsMem, rfl, rfl, rfl, rfl,
          hPresStrict.1, hPresStrict.2, ?_⟩
        intro f hfMem hfKey
        rw [List.all_eq_true] at hAllElided
        exact hAllElided f (List.mem_filter.mpr ⟨hfMem, hfKey⟩)
      · cases hsSome
    · cases hsSome

end AIRLean.Verdict.FastMathElision
