import Std.Data.HashMap
import AIRLean.IR.Syntax

/-!
# Loop-carried integer reduction accumulator overflow bounds (`T1-4b`)

Inductive bound model for loop-carried 32-bit signed integer reduction accumulators such as
`i8 * i8 -> i32`, `i16 * i16 -> i32`, and `i32` sum reductions:

  `|acc_k| ≤ |acc_0| + k * maxStep`

Zero false positives by design:
* When `accumSafeSigned32B s = true`, `accumSafeSigned32B_sound` proves that NO signed 32-bit
  overflow can occur at any iteration `k ≤ s.tripCount`.
* When `accumExceedsSigned32B s = true`, `accumExceedsSigned32B_witness` exhibits a concrete
  extremal per-iteration step in `[s.stepLo, s.stepHi]` whose sum after `s.tripCount` iterations
  strictly exceeds `2^31 - 1` or falls strictly below `-2^31`.
* Accumulator overflow findings are strictly `SUSPECT` (`AccumVerdict.suspect`), never `DEFINITE`,
  unless backed by exact untainted witness replay (real kernel inputs may not hit extremal bounds).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Overflow
open AIRLean.IR

/-- Minimum signed 32-bit integer: `-2^31 = -2147483648`. -/
def i32Min : Int := -(2 ^ 31)

/-- Maximum signed 32-bit integer: `2^31 - 1 = 2147483647`. -/
def i32Max : Int := 2 ^ 31 - 1

/-- Whether `v` lies inside signed 32-bit range `[-2^31, 2^31 - 1]`. -/
def inSigned32 (v : Int) : Prop := i32Min ≤ v ∧ v ≤ i32Max

/-- Canonical per-iteration reduction step kinds for integer accumulators. -/
inductive AccumStepKind where
  /-- Signed `i8 * i8 -> i32`: achievable step range `[-16256, 16384]`, `maxStep = 16384`. -/
  | i8MulI8
  /-- Unsigned `u8 * u8 -> i32`: achievable step range `[0, 65025]`, `maxStep = 65025`. -/
  | u8MulU8
  /-- Mixed signed/unsigned `i8 * u8 -> i32`: achievable step range `[-32640, 32385]`, `maxStep = 32640`. -/
  | i8MulU8
  /-- Signed `i16 * i16 -> i32`: achievable step range `[-1073709056, 1073741824]`, `maxStep = 1073741824`. -/
  | i16MulI16
  /-- Plain `i32` sum reduction: step range `[-2^31, 2^31 - 1]`, `maxStep = 2^31`. -/
  | i32Sum
  /-- General symmetric step bound `|step| ≤ maxStep`. -/
  | bounded (maxStep : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- Exact achievable `[stepLo, stepHi]` interval for each reduction step kind. -/
def AccumStepKind.stepRange : AccumStepKind → Int × Int
  | .i8MulI8 => (-16256, 16384)
  | .u8MulU8 => (0, 65025)
  | .i8MulU8 => (-32640, 32385)
  | .i16MulI16 => (-1073709056, 1073741824)
  | .i32Sum => (-(2 ^ 31), 2 ^ 31 - 1)
  | .bounded m => (-(m : Int), (m : Int))

/-- Worst-case per-iteration step magnitude `maxStep : Nat`. -/
def AccumStepKind.maxStep : AccumStepKind → Nat
  | .i8MulI8 => 16384
  | .u8MulU8 => 65025
  | .i8MulU8 => 32640
  | .i16MulI16 => 1073741824
  | .i32Sum => 2 ^ 31
  | .bounded m => m

/-- Human-readable label for a reduction step kind. -/
def AccumStepKind.label : AccumStepKind → String
  | .i8MulI8 => "i8*i8->i32"
  | .u8MulU8 => "u8*u8->i32"
  | .i8MulU8 => "i8*u8->i32"
  | .i16MulI16 => "i16*i16->i32"
  | .i32Sum => "i32->i32"
  | .bounded m => s!"bounded({m})->i32"

/-- Specification of a loop-carried integer reduction accumulator:
`acc_{j+1} = acc_j + step_j` for `0 ≤ j < tripCount`, starting at `initVal`,
with per-iteration step in `[stepLo, stepHi]` and magnitude `|step_j| ≤ maxStep`. -/
structure IntAccumSpec where
  initVal : Int := 0
  tripCount : Nat
  maxStep : Nat
  stepLo : Int := -(maxStep : Int)
  stepHi : Int := (maxStep : Int)
  deriving Repr, Inhabited, BEq

/-- Well-formedness of an `IntAccumSpec`: `stepLo ≤ stepHi` and both endpoints satisfy `|·| ≤ maxStep`. -/
def IntAccumSpec.wf (s : IntAccumSpec) : Prop :=
  s.stepLo ≤ s.stepHi ∧ s.stepLo.natAbs ≤ s.maxStep ∧ s.stepHi.natAbs ≤ s.maxStep

/-- Construct a well-formed `IntAccumSpec` from a canonical `AccumStepKind`. -/
def IntAccumSpec.ofKind (kind : AccumStepKind) (tripCount : Nat) (initVal : Int := 0) :
    IntAccumSpec :=
  let (lo, hi) := kind.stepRange
  { initVal, tripCount, maxStep := kind.maxStep, stepLo := lo, stepHi := hi }

/-- Negate the per-iteration step interval for a subtracting accumulator
`acc_{j+1} = acc_j - step_j = acc_j + (-step_j)`, mapping `[stepLo, stepHi]` to
`[-stepHi, -stepLo]` while preserving `maxStep` and well-formedness. -/
def IntAccumSpec.negateStep (s : IntAccumSpec) : IntAccumSpec :=
  { s with stepLo := -s.stepHi, stepHi := -s.stepLo }

/-- Concrete recurrence `acc_{k+1} = acc_k + steps k` starting at `initVal`. -/
def accumRun (initVal : Int) (steps : Nat → Int) : Nat → Int
  | 0 => initVal
  | k + 1 => accumRun initVal steps k + steps k

/-- Concrete subtracting recurrence `acc_{k+1} = acc_k - steps k` starting at `initVal`. -/
def accumRunSub (initVal : Int) (steps : Nat → Int) : Nat → Int
  | 0 => initVal
  | k + 1 => accumRunSub initVal steps k - steps k

/-- Inductive worst-case magnitude bound: `|acc_0| + tripCount * maxStep`. -/
def accumBound (s : IntAccumSpec) : Nat :=
  s.initVal.natAbs + s.tripCount * s.maxStep

/-- Decidable sufficient safety check: `|acc_0| + tripCount * maxStep ≤ 2^31 - 1`. -/
def accumSafeSigned32B (s : IntAccumSpec) : Bool :=
  decide (accumBound s ≤ 2 ^ 31 - 1)

/-- Decidable extremal overflow check: whether repeating `stepHi` or `stepLo` for `tripCount`
iterations strictly exceeds `2^31 - 1` or goes strictly below `-2^31`. -/
def accumExceedsSigned32B (s : IntAccumSpec) : Bool :=
  let hiEnd := s.initVal + (s.tripCount : Int) * s.stepHi
  let loEnd := s.initVal + (s.tripCount : Int) * s.stepLo
  decide (hiEnd > i32Max ∨ hiEnd < i32Min ∨ loEnd < i32Min ∨ loEnd > i32Max)

/-- Concrete extremal `(step, endVal)` witness when `accumExceedsSigned32B s = true`. -/
def accumWitness (s : IntAccumSpec) : Option (Int × Int) :=
  let hiEnd := s.initVal + (s.tripCount : Int) * s.stepHi
  let loEnd := s.initVal + (s.tripCount : Int) * s.stepLo
  if hiEnd > i32Max || hiEnd < i32Min then some (s.stepHi, hiEnd)
  else if loEnd < i32Min || loEnd > i32Max then some (s.stepLo, loEnd)
  else none

/-- Verdict tier of static accumulator bound analysis (strictly `safe` / `suspect` / `unknown`;
never `DEFINITE` without exact untainted witness replay). -/
inductive AccumVerdict where
  | safe
  | suspect (reason : String)
  | unknown
  deriving Repr, Inhabited, BEq, DecidableEq

/-- Classify an `IntAccumSpec` into `safe`, `suspect`, or `unknown`. -/
def classifyAccum (s : IntAccumSpec) : AccumVerdict :=
  if accumSafeSigned32B s then .safe
  else if accumExceedsSigned32B s then .suspect "loop-carried i32 reduction accumulator may overflow"
  else .unknown

/-! ### Soundness & Witness Theorems -/

/-- **Inductive magnitude bound**: `|acc_k| ≤ |acc_0| + k * maxStep`. -/
theorem accumRun_abs_le (initVal : Int) (steps : Nat → Int) (maxStep : Nat) :
    ∀ k, (∀ j, j < k → (steps j).natAbs ≤ maxStep) →
      (accumRun initVal steps k).natAbs ≤ initVal.natAbs + k * maxStep := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [accumRun]
  | succ k ih =>
    intro hstep
    have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hcur := hstep k (Nat.lt_succ_self k)
    simp only [accumRun]
    have htri := Int.natAbs_add_le (accumRun initVal steps k) (steps k)
    have hmul : (k + 1) * maxStep = k * maxStep + maxStep := Nat.succ_mul k maxStep
    omega

/-- Constant per-iteration step closed form: `acc_k = initVal + k * c`. -/
theorem accumRun_const (initVal c : Int) :
    ∀ k, accumRun initVal (fun _ => c) k = initVal + (k : Int) * c := by
  intro k
  induction k with
  | zero => simp [accumRun]
  | succ k ih =>
    simp only [accumRun, ih]
    have h1 : ((k + 1 : Nat) : Int) * c = (k : Int) * c + c := by
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk, Int.add_mul, Int.one_mul]
    omega

/-- **Soundness of `accumSafeSigned32B`**: if `accumSafeSigned32B s = true`, then for every
step sequence bounded by `s.maxStep` and every iteration `k ≤ s.tripCount`, the accumulator
value stays strictly within signed 32-bit bounds `[-2^31, 2^31 - 1]` (no overflow). -/
theorem accumSafeSigned32B_sound (s : IntAccumSpec) (steps : Nat → Int)
    (hsafe : accumSafeSigned32B s = true)
    (hstep : ∀ j, j < s.tripCount → (steps j).natAbs ≤ s.maxStep) :
    ∀ k, k ≤ s.tripCount → inSigned32 (accumRun s.initVal steps k) := by
  intro k hk
  have hsafe' : s.initVal.natAbs + s.tripCount * s.maxStep ≤ 2 ^ 31 - 1 :=
    of_decide_eq_true hsafe
  have habs := accumRun_abs_le s.initVal steps s.maxStep k
    (fun j hj => hstep j (Nat.lt_of_lt_of_le hj hk))
  have hmul : k * s.maxStep ≤ s.tripCount * s.maxStep := Nat.mul_le_mul_right s.maxStep hk
  have hle : (accumRun s.initVal steps k).natAbs ≤ 2 ^ 31 - 1 :=
    Nat.le_trans habs (Nat.le_trans (Nat.add_le_add_left hmul _) hsafe')
  unfold inSigned32 i32Min i32Max
  omega

/-- **Concrete witness for `accumExceedsSigned32B`**: whenever `accumExceedsSigned32B s = true`
on a well-formed spec `s`, there exists a concrete extremal step `step ∈ [s.stepLo, s.stepHi]`
with `|step| ≤ s.maxStep` such that running `s.tripCount` iterations exceeds `2^31 - 1` or
falls below `-2^31`. -/
theorem accumExceedsSigned32B_witness (s : IntAccumSpec) (hwf : s.wf)
    (hex : accumExceedsSigned32B s = true) :
    ∃ step : Int, s.stepLo ≤ step ∧ step ≤ s.stepHi ∧ step.natAbs ≤ s.maxStep ∧
      (accumRun s.initVal (fun _ => step) s.tripCount > i32Max ∨
       accumRun s.initVal (fun _ => step) s.tripCount < i32Min) := by
  obtain ⟨hlo_le_hi, hlo_abs, hhi_abs⟩ := hwf
  simp only [accumExceedsSigned32B, decide_eq_true_eq] at hex
  rcases hex with h1 | h2 | h3 | h4
  · refine ⟨s.stepHi, hlo_le_hi, Int.le_refl _, hhi_abs, Or.inl ?_⟩
    rw [accumRun_const]; exact h1
  · refine ⟨s.stepHi, hlo_le_hi, Int.le_refl _, hhi_abs, Or.inr ?_⟩
    rw [accumRun_const]; exact h2
  · refine ⟨s.stepLo, Int.le_refl _, hlo_le_hi, hlo_abs, Or.inr ?_⟩
    rw [accumRun_const]; exact h3
  · refine ⟨s.stepLo, Int.le_refl _, hlo_le_hi, hlo_abs, Or.inl ?_⟩
    rw [accumRun_const]; exact h4

/-- `accumSafeSigned32B` and `accumExceedsSigned32B` are mutually exclusive on well-formed specs. -/
theorem accumSafe_disjoint_exceeds (s : IntAccumSpec) (hwf : s.wf) :
    ¬ (accumSafeSigned32B s = true ∧ accumExceedsSigned32B s = true) := by
  rintro ⟨hsafe, hex⟩
  obtain ⟨step, _, _, habs, hover⟩ := accumExceedsSigned32B_witness s hwf hex
  have hin := accumSafeSigned32B_sound s (fun _ => step) hsafe (fun _ _ => habs) s.tripCount (Nat.le_refl _)
  unfold inSigned32 at hin
  omega

/-- Every canonical reduction step kind yields a well-formed `IntAccumSpec`. -/
theorem IntAccumSpec.ofKind_wf (kind : AccumStepKind) (tripCount : Nat) (initVal : Int := 0) :
    (IntAccumSpec.ofKind kind tripCount initVal).wf := by
  cases kind <;> simp [IntAccumSpec.ofKind, IntAccumSpec.wf, AccumStepKind.stepRange,
    AccumStepKind.maxStep] <;> omega

/-- Negating the step interval preserves well-formedness. -/
theorem IntAccumSpec.negateStep_wf (s : IntAccumSpec) (hwf : s.wf) : s.negateStep.wf := by
  obtain ⟨hlo_le_hi, hlo_abs, hhi_abs⟩ := hwf
  refine ⟨by simp only [IntAccumSpec.negateStep]; omega, ?_, ?_⟩
  · simpa [IntAccumSpec.negateStep] using hhi_abs
  · simpa [IntAccumSpec.negateStep] using hlo_abs

/-- Subtracting `steps k` each iteration equals adding `-steps k` each iteration. -/
theorem accumRunSub_eq_neg (initVal : Int) (steps : Nat → Int) :
    ∀ k, accumRunSub initVal steps k = accumRun initVal (fun j => -steps j) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [accumRunSub, accumRun, ih]
    omega

/-- **Concrete witness for subtracting accumulators**: whenever `accumExceedsSigned32B s.negateStep`
holds on a well-formed spec `s`, there exists a concrete step `step ∈ [s.stepLo, s.stepHi]` with
`|step| ≤ s.maxStep` whose subtracting recurrence strictly exceeds `i32Max` or falls below `i32Min`. -/
theorem accumExceedsSigned32B_negateStep_witness (s : IntAccumSpec) (hwf : s.wf)
    (hex : accumExceedsSigned32B s.negateStep = true) :
    ∃ step : Int, s.stepLo ≤ step ∧ step ≤ s.stepHi ∧ step.natAbs ≤ s.maxStep ∧
      (accumRunSub s.initVal (fun _ => step) s.tripCount > i32Max ∨
       accumRunSub s.initVal (fun _ => step) s.tripCount < i32Min) := by
  obtain ⟨negStep, hlo, hhi, habs, hover⟩ :=
    accumExceedsSigned32B_witness s.negateStep (s.negateStep_wf hwf) hex
  refine ⟨-negStep, ?_, ?_, ?_, ?_⟩
  · simp only [IntAccumSpec.negateStep] at hhi; omega
  · simp only [IntAccumSpec.negateStep] at hlo; omega
  · simpa [IntAccumSpec.negateStep] using habs
  · rw [accumRunSub_eq_neg]
    simpa [IntAccumSpec.negateStep] using hover

/-- Extremal `i8 * i8 -> i32` step values (`16384` and `-16256`) are achieved by concrete signed
8-bit inputs `(-128, -128)` and `(-128, 127)`. -/
theorem i8MulI8_extremal_achievable :
    (∃ a b : Int, -128 ≤ a ∧ a ≤ 127 ∧ -128 ≤ b ∧ b ≤ 127 ∧ a * b = 16384) ∧
    (∃ a b : Int, -128 ≤ a ∧ a ≤ 127 ∧ -128 ≤ b ∧ b ≤ 127 ∧ a * b = -16256) := by
  exact ⟨⟨-128, -128, by omega, by omega, by omega, by omega, by decide⟩,
         ⟨-128, 127, by omega, by omega, by omega, by omega, by decide⟩⟩

/-- Extremal `i16 * i16 -> i32` step values (`1073741824` and `-1073709056`) are achieved by
concrete signed 16-bit inputs `(-32768, -32768)` and `(-32768, 32767)`. -/
theorem i16MulI16_extremal_achievable :
    (∃ a b : Int, -32768 ≤ a ∧ a ≤ 32767 ∧ -32768 ≤ b ∧ b ≤ 32767 ∧ a * b = 1073741824) ∧
    (∃ a b : Int, -32768 ≤ a ∧ a ≤ 32767 ∧ -32768 ≤ b ∧ b ≤ 32767 ∧ a * b = -1073709056) := by
  exact ⟨⟨-32768, -32768, by omega, by omega, by omega, by omega, by decide⟩,
         ⟨-32768, 32767, by omega, by omega, by omega, by omega, by decide⟩⟩

/-- Soundness of `classifyAccum .safe`: backed by `accumSafeSigned32B`. -/
theorem classifyAccum_safe_sound {s : IntAccumSpec} (h : classifyAccum s = .safe) :
    accumSafeSigned32B s = true := by
  unfold classifyAccum at h
  split at h
  · assumption
  · split at h <;> cases h

/-- Witness backing of `classifyAccum .suspect`: backed by `accumExceedsSigned32B`. -/
theorem classifyAccum_suspect_exceeds {s : IntAccumSpec} {r : String}
    (h : classifyAccum s = .suspect r) :
    accumExceedsSigned32B s = true := by
  unfold classifyAccum at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-! ### Bounded-fuel AIR IR loop-carried reduction accumulator detector -/

private def accumValTy : Value → Ty
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t | .agg t _ | .cexpr t _ => t
  | .md _ => .metadata

private def accumIntBits (m : Module) : Ty → Option Nat
  | .int b => some b
  | t => match m.resolve t with
    | .int b => some b
    | _ => none

/-- Classify a widened narrow operand `(sext/zext iW -> i32)` returning `(width, signed)`. -/
private def narrowExtInfo (m : Module) (defs : Std.HashMap String Instr) :
    Nat → Value → Option (Nat × Bool)
  | 0, _ => none
  | fuel + 1, .local name _ =>
    match defs.get? name with
    | none => none
    | some ins =>
      match ins.op with
      | .cast .sext a _ => (accumIntBits m (accumValTy a)).map (·, true)
      | .cast .zext a _ => (accumIntBits m (accumValTy a)).map (·, false)
      | .freeze a => narrowExtInfo m defs fuel a
      | _ => none
  | _, _ => none

/-- Classify a per-iteration `i32` reduction step expression into an `AccumStepKind`. -/
def classifyAccumStep (m : Module) (defs : Std.HashMap String Instr) :
    Nat → Value → AccumStepKind
  | 0, _ => .i32Sum
  | _, .int _ c => .bounded c.natAbs
  | fuel + 1, .local name _ =>
    match defs.get? name with
    | none => .i32Sum
    | some ins =>
      match ins.op with
      | .bin .mul a b =>
        match narrowExtInfo m defs 4 a, narrowExtInfo m defs 4 b with
        | some (8, true), some (8, true) => .i8MulI8
        | some (8, false), some (8, false) => .u8MulU8
        | some (8, true), some (8, false) | some (8, false), some (8, true) => .i8MulU8
        | some (16, true), some (16, true) => .i16MulI16
        | _, _ => .i32Sum
      | .cast .sext a _ =>
        match accumIntBits m (accumValTy a) with
        | some 8 => .bounded 128
        | some 16 => .bounded 32768
        | _ => .i32Sum
      | .cast .zext a _ =>
        match accumIntBits m (accumValTy a) with
        | some 8 => .bounded 255
        | some 16 => .bounded 65535
        | _ => .i32Sum
      | .freeze a => classifyAccumStep m defs fuel a
      | _ => .i32Sum
  | _, _ => .i32Sum

/-- A detected loop-carried `i32` reduction accumulator in an AIR kernel. -/
structure DetectedAccum where
  phi : String
  line : Nat
  kind : AccumStepKind
  spec : IntAccumSpec
  verdict : AccumVerdict
  deriving Repr, Inhabited

/-- Extract a constant trip count from a simple latch `condbr` branching back to header `hdrLabel`,
given header induction-variable phis `iv -> (initVal, nextName, stepVal)`. -/
private def latchTripCount (defs : Std.HashMap String Instr) (hdrLabel : String)
    (latch : Block) (ivs : Std.HashMap String (Int × String × Int)) : Option Nat := do
  let term ← latch.instrs.back?
  let .condbr (.local condName _) tLbl fLbl := term.op | none
  let continueOnTrue := tLbl == hdrLabel
  let continueOnFalse := fLbl == hdrLabel
  if continueOnTrue == continueOnFalse then none
  let condIns ← defs.get? condName
  let .icmp pred lhs rhs := condIns.op | none
  -- Normalise so `continuePred` is the predicate under which the loop continues to `hdrLabel`.
  let flip : ICmp → ICmp
    | .eq => .ne | .ne => .eq
    | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle
    | .ult => .uge | .uge => .ult | .ule => .ugt | .ugt => .ule
  let swap : ICmp → ICmp
    | .eq => .eq | .ne => .ne
    | .slt => .sgt | .sgt => .slt | .sle => .sge | .sge => .sle
    | .ult => .ugt | .ugt => .ult | .ule => .uge | .uge => .ule
  let cpred := if continueOnTrue then pred else flip pred
  let (varName, bound, p) ← match lhs, rhs with
    | .local vn _, .int _ k => some (vn, k, cpred)
    | .int _ k, .local vn _ => some (vn, k, swap cpred)
    | _, _ => none
  -- Match `varName` against either `nextName` (do-while latch: `i.next < K`) or `phiName`.
  for (phiName, (initV, nextName, stepV)) in ivs.toList do
    if stepV == 1 && initV ≥ 0 then
      if varName == nextName then
        -- Executed once before checking `i + 1 < K`: runs for i = initV .. K - 1 -> K - initV iters
        match p with
        | .slt | .ult | .ne =>
          if bound > initV then return (bound - initV).toNat
        | .sle | .ule =>
          if bound ≥ initV then return (bound - initV + 1).toNat
        | _ => pure ()
      else if varName == phiName then
        match p with
        | .slt | .ult | .ne =>
          if bound > initV then return (bound - initV).toNat
        | .sle | .ule =>
          if bound ≥ initV then return (bound - initV + 1).toNat
        | _ => pure ()
  none

private def termSuccs (i : Instr) : List String :=
  match i.op with
  | .br l => [l]
  | .condbr _ t f => [t, f]
  | .switch _ d cs => d :: cs.map (·.2)
  | _ => []

/-- Scan an AIR function `f` for loop-carried `i32` reduction accumulators with constant trip
counts and classify each via `classifyAccum` (always `safe` / `suspect` / `unknown`, never
`DEFINITE`). -/
def detectIntAccums (m : Module) (f : Function) : Array DetectedAccum := Id.run do
  let n := f.blocks.size
  if n == 0 then return #[]
  let mut defs : Std.HashMap String Instr := {}
  let mut labels : Std.HashMap String Nat := {}
  for h : bi in [0:n] do
    let b := f.blocks[bi]
    labels := labels.insert b.label bi
    for i in b.instrs do
      if let some r := i.res then defs := defs.insert r i
  let succ : Array (List Nat) := f.blocks.map fun b =>
    ((b.instrs.back?.map termSuccs).getD []).filterMap labels.get?
  let mut out : Array DetectedAccum := #[]
  for h : hb in [0:n] do
    let hdr := f.blocks[hb]
    -- Blocks reachable from header `hb`
    let mut fwd := (Array.replicate n false).set! hb true
    let mut work := [hb]
    for _ in [0:n + 1] do
      match work with
      | [] => break
      | x :: rest =>
        work := rest
        for y in succ[x]! do
          if !fwd[y]! then
            fwd := fwd.set! y true
            work := y :: work
    -- Collect simple constant-step induction variables at header `hb`
    let mut ivs : Std.HashMap String (Int × String × Int) := {}
    for i in hdr.instrs do
      let .phi inc := i.op | continue
      let some pname := i.res | continue
      let back := inc.filter fun (_, lbl) => (labels.get? lbl).any (fwd[·]!)
      let entry := inc.filter fun (_, lbl) => !((labels.get? lbl).any (fwd[·]!))
      if back.length == 1 && entry.length == 1 then
        match entry.head!, back.head! with
        | (.int _ initV, _), (.local nextName _, _) =>
          if let some nextIns := defs.get? nextName then
            match nextIns.op with
            | .bin .add (.local a _) (.int _ stepV) =>
              if a == pname then ivs := ivs.insert pname (initV, nextName, stepV)
            | .bin .add (.int _ stepV) (.local a _) =>
              if a == pname then ivs := ivs.insert pname (initV, nextName, stepV)
            | _ => pure ()
        | _, _ => pure ()
    -- Inspect i32 accumulator phis at header `hb`
    for i in hdr.instrs do
      let .phi inc := i.op | continue
      let some pname := i.res | continue
      if ivs.contains pname then continue
      if accumIntBits m i.ty != some 32 then continue
      let back := inc.filter fun (_, lbl) => (labels.get? lbl).any (fwd[·]!)
      let entry := inc.filter fun (_, lbl) => !((labels.get? lbl).any (fwd[·]!))
      if back.length != 1 || entry.length != 1 then continue
      let (initVal?, _) := entry.head!
      let (backVal, backLbl) := back.head!
      let initC? : Option Int := match initVal? with
        | .int _ c =>
          let r := c % (2 ^ 32)
          some (if r ≥ 2 ^ 31 then r - 2 ^ 32 else r)
        | .zero _ => some 0
        | _ => none
      let some initC := initC? | continue
      let some backBi := labels.get? backLbl | continue
      let some trip := latchTripCount defs hdr.label f.blocks[backBi]! ivs | continue
      let .local nextName _ := backVal | continue
      let some nextIns := defs.get? nextName | continue
      let stepInfo? : Option (Value × Bool) := match nextIns.op with
        | .bin .add a@(.local an _) b => if an == pname then some (b, false) else
            match b with
            | .local bn _ => if bn == pname then some (a, false) else none
            | _ => none
        | .bin .add a (.local bn _) => if bn == pname then some (a, false) else none
        | .bin .sub (.local an _) b => if an == pname then some (b, true) else none
        | _ => none
      let some (stepVal, isSub) := stepInfo? | continue
      -- Skip trivial loop-invariant constant steps (those are IVs, not data reductions)
      match stepVal with
      | .int _ _ => continue
      | _ =>
        let kind := classifyAccumStep m defs 6 stepVal
        let baseSpec := IntAccumSpec.ofKind kind trip initC
        let spec := if isSub then baseSpec.negateStep else baseSpec
        let verdict := classifyAccum spec
        out := out.push { phi := pname, line := i.line, kind, spec, verdict }
  return out

end AIRLean.Overflow
