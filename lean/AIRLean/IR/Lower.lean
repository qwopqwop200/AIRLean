import AIRLean.IR.LowerDefs
import AIRLean.Sem.Concrete
import AIRLean.Sem.IntVProof

/-!
# Semantics-Preservation Proofs for Core AIR Canonicalization & Lowering (`AIRLean.IR.Lower`)

Proof-only module (NEVER imported by `AirleanBin`). Proves:
1. `canonICmp_icmpE_eq`, `canonICmp_wide_eq`, `canonICmp_intSpec_eq`, `canonICmp_concrete_eq`:
   `canonICmp` / `canonICmpPair` preserves `Sem.Int.icmp`, `Sem.Int.Wide.icmp`,
   `Sem.IntSpec.icmp`, and `Sem.Concrete.icmp` bit-for-bit (including error cases).
2. `canonFCmp_float_eq`, `canonFCmp_concrete_eq`:
   `canonFCmp` / `canonFCmpPair` preserves `Sem.Float.fcmp` and `Sem.Concrete.fcmp` bit-for-bit
   on all floats (including NaNs, infinities, signed zeros, and subnormals with or without FTZ).
3. `pcast_addrspacecast_same_ty`: sound identity elision for same-type `addrspacecast`.
4. `parseConvert_spec`, `classifyIntrinsic_convert_iff`, `classifyIntrinsic_memOp_iff`,
   `classifyIntrinsic_lifetime_iff`, `classifyIntrinsic_nop_iff`, `isNopIntrinsic_iff`:
   exact specifications of `parseConvert` and `classifyIntrinsic`.
5. `lowerIntMinMax_sem`, `lowerAirAbs_sem`, `lowerIntClamp_sem`, `lowerExpect_sem`:
   lowering of scalar `smin`/`smax`/`umin`/`umax`, `air.abs`, `air.clamp`, and `llvm.expect`
   into core `icmp` + `select` + `sub` instructions preserves `Sem.Int.V.intrinsic` for every
   width `1 ≤ w ≤ 64` (including poison propagation).
6. `lowerBlock_label`, `lowerFn_blocks_size`, `lowerFn_name`, `lowerModule_kernels`:
   structural preservation of CFG labels, function signatures, and module metadata.
-/

namespace AIRLean.IR.Lower
open AIRLean.IR
open AIRLean.Sem

/-! ## 1. `canonICmp` Semantics Preservation -/

theorem canonICmp_idem (p : ICmp) (a b : Value) :
    let (p', a', b') := canonICmp p a b
    canonICmp p' a' b' = (p', a', b') := by
  cases p <;> rfl

theorem canonICmp_icmpE_eq (p : ICmp) (w : Nat) (a b : UInt64) :
    let (p', a', b') := canonICmpPair p a b
    Sem.Int.icmp p' w a' b' = Sem.Int.icmp p w a b := by
  cases p <;> rfl

theorem canonICmp_wide_eq (p : ICmp) (w : Nat) (a b : UInt64 × UInt64) :
    let (p', a', b') := canonICmpPair p a b
    Sem.Int.Wide.icmp p' w a'.1 a'.2 b'.1 b'.2 = Sem.Int.Wide.icmp p w a.1 a.2 b.1 b.2 := by
  cases p <;> rfl

theorem canonICmp_intSpec_eq {w : Nat} (p : ICmp) (a b : BitVec w) :
    let (p', a', b') := canonICmpPair p a b
    Sem.IntSpec.icmp p' a' b' = Sem.IntSpec.icmp p a b := by
  cases p <;> rfl

private theorem concrete_icmp_swap (p q : ICmp)
    (hi : ∀ w x y, Sem.Int.icmp p w y x = Sem.Int.icmp q w x y)
    (hw : ∀ w l1 h1 l2 h2, Sem.Int.Wide.icmp p w l2 h2 l1 h1 = Sem.Int.Wide.icmp q w l1 h1 l2 h2)
    (a b : Val) :
    Sem.Concrete.icmp p b a = Sem.Concrete.icmp q a b := by
  cases a <;> cases b <;> simp only [Sem.Concrete.icmp]
  case int.int w1 x1 w2 x2 =>
    by_cases h : w1 = w2
    · subst h; simp only [beq_self_eq_true, Bool.true_and, hi]
    · simp only [beq_false_of_ne h, beq_false_of_ne (Ne.symm h), Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
  case wide.wide w1 l1 h1 w2 l2 h2 =>
    by_cases h : w1 = w2
    · subst h; simp only [beq_self_eq_true, Bool.true_and, hw]
    · simp only [beq_false_of_ne h, beq_false_of_ne (Ne.symm h), Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]

theorem canonICmp_concrete_eq (p : ICmp) (a b : Val) :
    let (p', a', b') := canonICmpPair p a b
    Sem.Concrete.icmp p' a' b' = Sem.Concrete.icmp p a b := by
  cases p
  case ugt => exact concrete_icmp_swap .ult .ugt (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) a b
  case uge => exact concrete_icmp_swap .ule .uge (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) a b
  case sgt => exact concrete_icmp_swap .slt .sgt (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) a b
  case sge => exact concrete_icmp_swap .sle .sge (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) a b
  all_goals rfl

/-! ## 2. `canonFCmp` Semantics Preservation & Identity Cast -/

theorem canonFCmp_idem (p : FCmp) (a b : Value) :
    let (p', a', b') := canonFCmp p a b
    canonFCmp p' a' b' = (p', a', b') := by
  cases p <;> rfl

theorem canonFCmp_float_eq (ftz : Bool) (p : FCmp) (k : FKind) (a b : UInt64) :
    let (p', a', b') := canonFCmpPair p a b
    Sem.Float.fcmp p' k ftz a' b' = Sem.Float.fcmp p k ftz a b := by
  cases p <;> simp only [canonFCmpPair, Sem.Float.fcmp, Bool.or_comm] <;> rfl

theorem canonFCmp_concrete_eq (ftz : Bool) (p : FCmp) (k : FKind) (a b : Val) :
    let (p', a', b') := canonFCmpPair p a b
    Sem.Concrete.fcmp ftz p' k a' b' = Sem.Concrete.fcmp ftz p k a b := by
  cases p <;> cases a <;> cases b <;>
    simp only [canonFCmpPair, Sem.Concrete.fcmp, Sem.Float.fcmp, Bool.or_comm]

theorem pcast_addrspacecast_same_ty (pt : Ty) (as : AddrSpace) (p : Ptr) :
    Sem.Concrete.pcast .addrspacecast (.ptr pt as) (.ptr as p) = .ok (.ptr as p) := by
  simp [Sem.Concrete.pcast, pure, Except.pure]

/-! ## 3. Exact Specifications of `parseConvert` and `classifyIntrinsic` -/

theorem parseConvert_spec (rest : List String) (spec : ConvertSpec) :
    parseConvert rest = some spec ↔
      (spec.sat = true ∧ rest = ["sat", spec.dk, spec.dt, spec.sk, spec.st]) ∨
      (spec.sat = false ∧ rest = [spec.dk, spec.dt, spec.sk, spec.st] ∧ spec.dk ≠ "sat") := by
  constructor
  · intro h
    unfold parseConvert at h
    split at h
    · cases h; exact Or.inl ⟨rfl, rfl⟩
    · rename_i dk dt sk st
      by_cases hsat : dk = "sat"
      · subst hsat; simp at h
      · simp only [beq_false_of_ne hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; exact Or.inr ⟨rfl, rfl, hsat⟩
    · cases h
  · rintro (⟨hs, rfl⟩ | ⟨hs, rfl, hne⟩)
    · cases spec; simp at hs; subst hs; rfl
    · cases spec with
      | mk sat dk dt sk st =>
        simp at hs hne; subst hs
        simp [parseConvert, beq_false_of_ne hne]

private theorem classifyLlvm_ne_convert (name : String) (rest : List String) (spec : ConvertSpec) :
    classifyLlvm name rest ≠ .convert spec := by
  intro h
  unfold classifyLlvm at h
  split at h <;> (try split at h) <;> cases h

private theorem classifyAir_convert_iff (name : String) (rest : List String) (spec : ConvertSpec) :
    classifyAir name rest = .convert spec ↔
      ∃ r, rest = "convert" :: r ∧ parseConvert r = some spec := by
  constructor
  · intro h
    unfold classifyAir at h
    split at h
    · rename_i r
      cases hp : parseConvert r with
      | none => rw [hp] at h; cases h
      | some sp => rw [hp] at h; cases h; exact ⟨r, rfl, hp⟩
    all_goals
      try dsimp only at h
      (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h
  · rintro ⟨r, rfl, hp⟩
    simp [classifyAir, hp]

theorem classifyIntrinsic_convert_iff (name : String) (spec : ConvertSpec) :
    classifyIntrinsic name = .convert spec ↔
      ∃ rest, name.splitOn "." = "air" :: "convert" :: rest ∧ parseConvert rest = some spec := by
  unfold classifyIntrinsic
  split
  · rename_i rest hs
    simp only [classifyLlvm_ne_convert, false_iff, not_exists, not_and]
    intro r h; rw [hs] at h; simp at h
  · rename_i rest hs
    rw [classifyAir_convert_iff]
    constructor
    · rintro ⟨r, rfl, hp⟩; exact ⟨r, hs, hp⟩
    · rintro ⟨r, h, hp⟩; rw [hs] at h; cases h; exact ⟨r, rfl, hp⟩
  · rename_i hneLlvm hneAir
    constructor
    · intro h; split at h <;> cases h
    · rintro ⟨r, h, _⟩; exact absurd h (hneAir ("convert" :: r))

private theorem classifyAir_ne_memOp (name : String) (rest : List String) (k : MemIntrKind) :
    classifyAir name rest ≠ .memOp k := by
  intro h
  unfold classifyAir at h
  split at h <;> (try dsimp only at h) <;> (try split at h) <;> (try split at h) <;>
    (try split at h) <;> cases h

private theorem classifyLlvm_memOp_iff (name : String) (rest : List String) (k : MemIntrKind) :
    classifyLlvm name rest = .memOp k ↔ ∃ r, rest = k.llvmName :: r := by
  constructor
  · intro h
    unfold classifyLlvm at h
    split at h
    all_goals
      first
      | (cases h; exact ⟨_, rfl⟩)
      | cases h
      | (split at h <;> cases h)
  · rintro ⟨r, rfl⟩
    cases k <;> rfl

theorem classifyIntrinsic_memOp_iff (name : String) (k : MemIntrKind) :
    classifyIntrinsic name = .memOp k ↔
      ∃ rest, name.splitOn "." = "llvm" :: k.llvmName :: rest := by
  unfold classifyIntrinsic
  split
  · rename_i rest hs
    rw [classifyLlvm_memOp_iff]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r, hs⟩
    · rintro ⟨r, h⟩; rw [hs] at h; cases h; exact ⟨r, rfl⟩
  · rename_i rest hs
    simp only [classifyAir_ne_memOp, false_iff, not_exists]
    intro r h; rw [hs] at h; simp at h
  · rename_i hneLlvm _
    constructor
    · intro h; split at h <;> cases h
    · rintro ⟨r, h⟩; exact absurd h (hneLlvm (k.llvmName :: r))

private theorem classifyAir_ne_lifetime (name : String) (rest : List String) (b : Bool) :
    classifyAir name rest ≠ .lifetime b := by
  intro h
  unfold classifyAir at h
  split at h <;> (try dsimp only at h) <;> (try split at h) <;> (try split at h) <;>
    (try split at h) <;> cases h

private theorem classifyLlvm_lifetime_iff (name : String) (rest : List String) (isStart : Bool) :
    classifyLlvm name rest = .lifetime isStart ↔
      ∃ r, rest = "lifetime" :: (if isStart then "start" else "end") :: r := by
  constructor
  · intro h
    unfold classifyLlvm at h
    split at h
    all_goals
      first
      | (cases h; exact ⟨_, rfl⟩)
      | cases h
      | (split at h <;> cases h)
  · rintro ⟨r, rfl⟩
    cases isStart <;> rfl

theorem classifyIntrinsic_lifetime_iff (name : String) (isStart : Bool) :
    classifyIntrinsic name = .lifetime isStart ↔
      ∃ rest, name.splitOn "." = "llvm" :: "lifetime" :: (if isStart then "start" else "end") :: rest := by
  unfold classifyIntrinsic
  split
  · rename_i rest hs
    rw [classifyLlvm_lifetime_iff]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r, hs⟩
    · rintro ⟨r, h⟩; rw [hs] at h; cases h; exact ⟨r, rfl⟩
  · rename_i rest hs
    simp only [classifyAir_ne_lifetime, false_iff, not_exists]
    intro r h; rw [hs] at h; simp at h
  · rename_i hneLlvm _
    constructor
    · intro h; split at h <;> cases h
    · rintro ⟨r, h⟩; exact absurd h (hneLlvm ("lifetime" :: (if isStart then "start" else "end") :: r))

private theorem classifyAir_ne_nop (name : String) (rest : List String) :
    classifyAir name rest ≠ .nop := by
  intro h
  unfold classifyAir at h
  split at h <;> (try dsimp only at h) <;> (try split at h) <;> (try split at h) <;>
    (try split at h) <;> cases h

private theorem classifyLlvm_nop_iff (name : String) (rest : List String) :
    classifyLlvm name rest = .nop ↔
      (∃ r, rest = "dbg" :: r) ∨
      (∃ r, rest = "assume" :: r) ∨
      (∃ r, rest = "experimental" :: "noalias" :: "scope" :: "decl" :: r) ∨
      (∃ r, rest = "invariant" :: r) := by
  constructor
  · intro h
    unfold classifyLlvm at h
    split at h
    all_goals
      first
      | (cases h; simp)
      | cases h
      | (split at h <;> cases h)
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩) <;> rfl

theorem classifyIntrinsic_nop_iff (name : String) :
    classifyIntrinsic name = .nop ↔
      (∃ rest, name.splitOn "." = "llvm" :: "dbg" :: rest) ∨
      (∃ rest, name.splitOn "." = "llvm" :: "assume" :: rest) ∨
      (∃ rest, name.splitOn "." = "llvm" :: "experimental" :: "noalias" :: "scope" :: "decl" :: rest) ∨
      (∃ rest, name.splitOn "." = "llvm" :: "invariant" :: rest) := by
  unfold classifyIntrinsic
  split
  · rename_i rest hs
    rw [classifyLlvm_nop_iff]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact Or.inl ⟨r, hs⟩
      · exact Or.inr (Or.inl ⟨r, hs⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r, hs⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨r, hs⟩))
    · rintro (⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩) <;> (rw [hs] at h; cases h)
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))
  · rename_i rest hs
    simp only [classifyAir_ne_nop, false_iff, not_or, not_exists]
    refine ⟨fun _ h => by rw [hs] at h; simp at h,
            fun _ h => by rw [hs] at h; simp at h,
            fun _ h => by rw [hs] at h; simp at h,
            fun _ h => by rw [hs] at h; simp at h⟩
  · rename_i hneLlvm _
    constructor
    · intro h; split at h <;> cases h
    · rintro (⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩)
      · exact absurd h (hneLlvm ("dbg" :: r))
      · exact absurd h (hneLlvm ("assume" :: r))
      · exact absurd h (hneLlvm ("experimental" :: "noalias" :: "scope" :: "decl" :: r))
      · exact absurd h (hneLlvm ("invariant" :: r))

theorem isNopIntrinsic_iff (name : String) :
    isNopIntrinsic name = true ↔ classifyIntrinsic name = .nop := by
  unfold isNopIntrinsic
  cases classifyIntrinsic name <;> simp

/-! ## 4. Semantics Preservation of Integer Intrinsic Lowering -/

private theorem bitvec_smin_eq_ite {w : Nat} (X Y : BitVec w) :
    (if X.slt Y then X else Y) = Sem.IntSpec.smin X Y := by
  unfold Sem.IntSpec.smin
  by_cases h : X.slt Y = true
  · have hle : X.sle Y = true := by
      simp only [BitVec.slt_eq_decide, BitVec.sle_eq_decide, decide_eq_true_eq] at h ⊢; omega
    simp [h, hle]
  · have hf : X.slt Y = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : X.sle Y = true
    · simp only [hle, ↓reduceIte]
      simp only [BitVec.slt_eq_decide, BitVec.sle_eq_decide, decide_eq_true_eq,
        decide_eq_false_iff_not] at hle hf
      exact BitVec.eq_of_toInt_eq (by omega)
    · simp [hle]

private theorem bitvec_smax_eq_ite {w : Nat} (X Y : BitVec w) :
    (if X.slt Y then Y else X) = Sem.IntSpec.smax X Y := by
  unfold Sem.IntSpec.smax
  rw [BitVec.sle_eq_not_slt]
  cases X.slt Y <;> simp

private theorem bitvec_umin_eq_ite {w : Nat} (X Y : BitVec w) :
    (if X.ult Y then X else Y) = Sem.IntSpec.umin X Y := by
  unfold Sem.IntSpec.umin
  by_cases h : X.ult Y = true
  · have hle : X.ule Y = true := by
      simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide, decide_eq_true_eq] at h ⊢; omega
    simp [h, hle]
  · have hf : X.ult Y = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : X.ule Y = true
    · simp only [hle, ↓reduceIte]
      simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide, decide_eq_true_eq,
        decide_eq_false_iff_not] at hle hf
      exact BitVec.eq_of_toNat_eq (by omega)
    · simp [hle]

private theorem bitvec_umax_eq_ite {w : Nat} (X Y : BitVec w) :
    (if X.ult Y then Y else X) = Sem.IntSpec.umax X Y := by
  unfold Sem.IntSpec.umax
  rw [BitVec.ule_eq_not_ult]
  cases X.ult Y <;> simp

/-- Lowered `icmp` + `select` evaluation for scalar integer min/max (`1 ≤ w ≤ 64`). -/
def evalLowerMinMax (w : Nat) (signed isMax : Bool) (a b : Val) : R Val := do
  let c ← Sem.Int.V.icmpV (if signed then .slt else .ult) a b
  Sem.Int.V.select (.int w) c (if isMax then b else a) (if isMax then a else b)

theorem evalLowerMinMax_eq_spec {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (signed isMax : Bool)
    (A B : Sem.IntSpec.IntW w) :
    evalLowerMinMax w signed isMax (Sem.Int.ofW w A) (Sem.Int.ofW w B) =
      .ok (Sem.Int.ofW w (Sem.IntSpec.lift2
        (fun X Y => .value (if isMax then Sem.IntSpec.max signed X Y else Sem.IntSpec.min signed X Y))
        A B)) := by
  unfold evalLowerMinMax
  rw [Sem.Int.V.icmpV_eq h0 hw]
  simp only [bind, Except.bind]
  cases isMax
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Sem.Int.V.select_eq]
    obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B
    any_goals rfl
    cases signed
    · change Except.ok (Sem.Int.ofW w (if BitVec.ofBool (X.ult Y) = 1#1 then .value X else .value Y)) =
        Except.ok (Sem.Int.ofW w (.value (Sem.IntSpec.umin X Y)))
      rw [← bitvec_umin_eq_ite]; cases X.ult Y <;> rfl
    · change Except.ok (Sem.Int.ofW w (if BitVec.ofBool (X.slt Y) = 1#1 then .value X else .value Y)) =
        Except.ok (Sem.Int.ofW w (.value (Sem.IntSpec.smin X Y)))
      rw [← bitvec_smin_eq_ite]; cases X.slt Y <;> rfl
  · simp only [↓reduceIte]
    rw [Sem.Int.V.select_eq]
    obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B
    any_goals rfl
    cases signed
    · change Except.ok (Sem.Int.ofW w (if BitVec.ofBool (X.ult Y) = 1#1 then .value Y else .value X)) =
        Except.ok (Sem.Int.ofW w (.value (Sem.IntSpec.umax X Y)))
      rw [← bitvec_umax_eq_ite]; cases X.ult Y <;> rfl
    · change Except.ok (Sem.Int.ofW w (if BitVec.ofBool (X.slt Y) = 1#1 then .value Y else .value X)) =
        Except.ok (Sem.Int.ofW w (.value (Sem.IntSpec.smax X Y)))
      rw [← bitvec_smax_eq_ite]; cases X.slt Y <;> rfl

/-- Semantics preservation of lowering scalar `llvm.{smin,smax,umin,umax}.*` and
`air.{min,max}.{s,u}.*` into `icmp` + `select` for all `1 ≤ w ≤ 64` (including poison). -/
theorem lowerIntMinMax_sem {w : Nat} (h0 : 0 < w) (hw : w ≤ 64)
    (name : String) (signed isMax : Bool) (A B : Sem.IntSpec.IntW w)
    (hname :
      (signed = true ∧ isMax = false ∧ ∃ r, name.splitOn "." = "llvm" :: "smin" :: r) ∨
      (signed = true ∧ isMax = true ∧ ∃ r, name.splitOn "." = "llvm" :: "smax" :: r) ∨
      (signed = false ∧ isMax = false ∧ ∃ r, name.splitOn "." = "llvm" :: "umin" :: r) ∨
      (signed = false ∧ isMax = true ∧ ∃ r, name.splitOn "." = "llvm" :: "umax" :: r) ∨
      (isMax = false ∧ ∃ r, name.splitOn "." = "air" :: "min" :: r ∧ r.dropLast.contains "s" = signed) ∨
      (isMax = true ∧ ∃ r, name.splitOn "." = "air" :: "max" :: r ∧ r.dropLast.contains "s" = signed)) :
    evalLowerMinMax w signed isMax (Sem.Int.ofW w A) (Sem.Int.ofW w B) =
      Sem.Int.V.intrinsic name #[Sem.Int.ofW w A, Sem.Int.ofW w B] := by
  rw [evalLowerMinMax_eq_spec h0 hw signed isMax A B]
  unfold Sem.Int.V.intrinsic
  rcases hname with
    ⟨rfl, rfl, r, hs⟩ | ⟨rfl, rfl, r, hs⟩ | ⟨rfl, rfl, r, hs⟩ | ⟨rfl, rfl, r, hs⟩ |
    ⟨rfl, r, hs, hsg⟩ | ⟨rfl, r, hs, hsg⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Sem.Int.V.llvm_smin h0 hw r A B]; rfl
  · simp only [hs, ↓reduceIte, Sem.Int.V.llvm_smax h0 hw r A B]; rfl
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Sem.Int.V.llvm_umin h0 hw r A B]; rfl
  · simp only [hs, ↓reduceIte, Sem.Int.V.llvm_umax h0 hw r A B]; rfl
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, hsg, Sem.Int.V.air_min h0 hw signed A B]
  · simp only [hs, ↓reduceIte, hsg, Sem.Int.V.air_max h0 hw signed A B]

/-- Semantics preservation of lowering `air.clamp.{s,u}.*` into two `icmp` + `select` pairs. -/
theorem lowerIntClamp_sem {w : Nat} (h0 : 0 < w) (hw : w ≤ 64)
    (signed : Bool) (A Lo Hi : Sem.IntSpec.IntW w) :
    (do
      let m1 ← evalLowerMinMax w signed true (Sem.Int.ofW w A) (Sem.Int.ofW w Lo)
      evalLowerMinMax w signed false m1 (Sem.Int.ofW w Hi)) =
    Sem.Int.V.airIntr "clamp" signed #[Sem.Int.ofW w A, Sem.Int.ofW w Lo, Sem.Int.ofW w Hi] := by
  rw [evalLowerMinMax_eq_spec h0 hw signed true A Lo]
  simp only [bind, Except.bind]
  rw [evalLowerMinMax_eq_spec h0 hw signed false _ Hi, Sem.Int.V.air_clamp h0 hw signed A Lo Hi]
  obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | L⟩ := Lo <;> obtain ⟨_ | H⟩ := Hi <;> rfl

/-- Semantics preservation of lowering `air.abs.{s,u}.*` into `icmp slt` + `sub` + `select`. -/
theorem lowerAirAbs_sem {w : Nat} (h0 : 0 < w) (hw : w ≤ 64)
    (signed : Bool) (A : Sem.IntSpec.IntW w) :
    (if signed then do
        let c ← Sem.Int.V.icmpV .slt (Sem.Int.ofW w A) (Sem.Int.ofW w (.value 0#w))
        let n ← Sem.Int.V.binop .sub {} (Sem.Int.ofW w (.value 0#w)) (Sem.Int.ofW w A)
        Sem.Int.V.select (.int w) c n (Sem.Int.ofW w A)
     else
        Sem.Int.V.select (.int w) (Sem.Int.ofW 1 (.value 1#1)) (Sem.Int.ofW w A) (Sem.Int.ofW w A)) =
    Sem.Int.V.airIntr "abs" signed #[Sem.Int.ofW w A] := by
  rw [Sem.Int.V.air_abs h0 hw signed A]
  cases signed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Sem.Int.V.select_eq]
    obtain ⟨_ | X⟩ := A <;> rfl
  · simp only [↓reduceIte]
    rw [Sem.Int.V.icmpV_eq h0 hw, Sem.Int.V.binop_eq h0 hw .sub rfl {}]
    simp only [bind, Except.bind, pure, Except.pure, Sem.Int.V.binSpec, Except.map, Sem.IntSpec.sub,
      Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_ | X⟩ := A
    · rw [Sem.Int.V.select_eq]; rfl
    · rw [Sem.Int.V.select_eq]
      have hslt : X.slt 0#w = X.msb := by
        rw [BitVec.slt_eq_decide, BitVec.toInt_zero, BitVec.msb_eq_toInt]
      change Except.ok (Sem.Int.ofW w (if BitVec.ofBool (X.slt 0#w) = 1#1 then .value (0#w - X) else .value X)) =
        Except.ok (Sem.Int.ofW w (.value X.abs))
      rw [hslt, BitVec.zero_sub, BitVec.abs]
      cases X.msb <;> rfl

/-- Semantics preservation of lowering `llvm.expect.*` `(v, _)` to `select i1 1, v, v`. -/
theorem lowerExpect_sem (ty : Ty) (rest : List String) (v exp : Val) :
    Sem.Int.V.select ty (.int 1 1) v v = Sem.Int.V.llvmIntr "expect" rest #[v, exp] := by
  rw [Sem.Int.V.llvm_expect rest #[v, exp] (by simp)]
  have hsel : Sem.Int.V.select ty (Sem.Int.ofW 1 (.value 1#1)) v v = .ok v := by
    rw [Sem.Int.V.select_ofW]; rfl
  simpa [Sem.Int.ofW, Sem.Int.u64] using hsel

/-! ## 5. Structural Preservation of CFG Labels and Module Metadata -/

theorem lowerBlock_label (b : Block) : (lowerBlock b).label = b.label := rfl

theorem lowerFn_blocks_size (f : Function) : (lowerFn f).blocks.size = f.blocks.size :=
  Array.size_map ..

theorem lowerFn_name (f : Function) : (lowerFn f).name = f.name := rfl

theorem lowerFn_params (f : Function) : (lowerFn f).params = f.params := rfl

theorem lowerFn_ret (f : Function) : (lowerFn f).ret = f.ret := rfl

theorem lowerFn_isDecl (f : Function) : (lowerFn f).isDecl = f.isDecl := by
  simp [Function.isDecl, lowerFn, Array.isEmpty]

theorem lowerModule_kernels (m : Module) : (lowerModule m).kernels = m.kernels := rfl

theorem lowerModule_globals (m : Module) : (lowerModule m).globals = m.globals := rfl

theorem lowerModule_types (m : Module) : (lowerModule m).types = m.types := rfl

theorem lowerModule_functions_length (m : Module) :
    (lowerModule m).functions.length = m.functions.length :=
  List.length_map ..

end AIRLean.IR.Lower
