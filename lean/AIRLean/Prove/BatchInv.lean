import Lean.Data.Json

/-! Pure-Lean ordered non-associative FP reduction-tree independence checker (`BatchInv`). -/

namespace AIRLean.Prove.BatchInv

open Lean

inductive FpDtype where | f16 | bf16 | f32 deriving Repr, BEq, DecidableEq, Inhabited, ReflBEq, LawfulBEq
inductive FastMathMode where | strict | fast | contractOnly deriving Repr, BEq, DecidableEq, Inhabited, ReflBEq, LawfulBEq
inductive RedBinOp where | fadd | fmul | fmax | fmin deriving Repr, BEq, DecidableEq, Inhabited, ReflBEq, LawfulBEq

inductive OrderedRedTree where
  | leaf (batchIdx : Nat) (innerIdx : Nat) (dt : FpDtype)
  | constBits (bits : UInt64) (dt : FpDtype)
  | bin (op : RedBinOp) (dt : FpDtype) (fm : FastMathMode) (lhs rhs : OrderedRedTree)
  | ffma (dt : FpDtype) (fm : FastMathMode) (a b c : OrderedRedTree)
  deriving Repr, BEq, DecidableEq, Inhabited

structure FpSemantics where
  evalBin : RedBinOp → FpDtype → FastMathMode → UInt64 → UInt64 → UInt64
  evalFma : FpDtype → FastMathMode → UInt64 → UInt64 → UInt64 → UInt64

abbrev BatchInput := Nat → Nat → UInt64

def OrderedRedTree.eval (sem : FpSemantics) (inp : BatchInput) : OrderedRedTree → UInt64
  | .leaf bIdx innerIdx _ => inp bIdx innerIdx
  | .constBits bits _ => bits
  | .bin op dt fm l r => sem.evalBin op dt fm (l.eval sem inp) (r.eval sem inp)
  | .ffma dt fm a b c => sem.evalFma dt fm (a.eval sem inp) (b.eval sem inp) (c.eval sem inp)

def OrderedRedTree.congruentFor (b1 b2 : Nat) : OrderedRedTree → OrderedRedTree → Bool
  | .leaf bi1 idx1 dt1, .leaf bi2 idx2 dt2 => bi1 == b1 && bi2 == b2 && idx1 == idx2 && dt1 == dt2
  | .constBits bits1 dt1, .constBits bits2 dt2 => bits1 == bits2 && dt1 == dt2
  | .bin op1 dt1 fm1 l1 r1, .bin op2 dt2 fm2 l2 r2 =>
    op1 == op2 && dt1 == dt2 && fm1 == fm2 && congruentFor b1 b2 l1 l2 && congruentFor b1 b2 r1 r2
  | .ffma dt1 fm1 a1 b1' c1, .ffma dt2 fm2 a2 b2' c2 =>
    dt1 == dt2 && fm1 == fm2 && congruentFor b1 b2 a1 a2 && congruentFor b1 b2 b1' b2' && congruentFor b1 b2 c1 c2
  | _, _ => false

def listCongruentFor (b1 b2 : Nat) : List OrderedRedTree → List OrderedRedTree → Bool
  | [], [] => true
  | t1 :: ts1, t2 :: ts2 => t1.congruentFor b1 b2 t2 && listCongruentFor b1 b2 ts1 ts2
  | _, _ => false

private def checkBatchAux (single : List OrderedRedTree) : Nat → List (List OrderedRedTree) → Bool
  | _, [] => true
  | i, itemTrees :: rest => listCongruentFor 0 i single itemTrees && checkBatchAux single (i + 1) rest

def checkBatchIndependent (singleLaunch : List OrderedRedTree) (batchedLaunch : List (List OrderedRedTree)) : Bool :=
  !singleLaunch.isEmpty && !batchedLaunch.isEmpty && checkBatchAux singleLaunch 0 batchedLaunch

theorem orderedRedTree_congruent_bitExact {b1 b2 : Nat} {t1 t2 : OrderedRedTree}
    (hcong : t1.congruentFor b1 b2 t2 = true) (sem : FpSemantics) (inp1 inp2 : BatchInput)
    (hinp : ∀ innerIdx, inp1 b1 innerIdx = inp2 b2 innerIdx) : t1.eval sem inp1 = t2.eval sem inp2 := by
  induction t1 generalizing t2 <;> cases t2 <;>
    simp only [OrderedRedTree.congruentFor, OrderedRedTree.eval, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hcong ⊢
  all_goals try (obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := hcong; exact hinp _)
  all_goals try exact hcong.1
  all_goals grind

private theorem listCongruentFor_bitExact {b1 b2 : Nat} :
    ∀ {xs ys : List OrderedRedTree}, listCongruentFor b1 b2 xs ys = true →
      ∀ (sem : FpSemantics) (inp1 inp2 : BatchInput), (∀ idx, inp1 b1 idx = inp2 b2 idx) →
        xs.map (OrderedRedTree.eval sem inp1) = ys.map (OrderedRedTree.eval sem inp2)
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => by cases h
  | _ :: _, _ :: _, h, sem, inp1, inp2, hinp => by
    simp only [listCongruentFor, Bool.and_eq_true] at h; simp only [List.map_cons]
    rw [orderedRedTree_congruent_bitExact h.1 sem inp1 inp2 hinp, listCongruentFor_bitExact h.2 sem inp1 inp2 hinp]

private theorem checkBatchAux_getElem {single : List OrderedRedTree} :
    ∀ (base : Nat) (batched : List (List OrderedRedTree)), checkBatchAux single base batched = true →
      ∀ (i : Nat) (hi : i < batched.length), listCongruentFor 0 (base + i) single batched[i] = true
  | _, [], _, _, hi => by cases hi
  | base, _ :: _, h, 0, _ => by simp only [checkBatchAux, Bool.and_eq_true] at h; simpa [Nat.add_zero] using h.1
  | base, _ :: rest, h, i + 1, hi => by
    simp only [checkBatchAux, Bool.and_eq_true] at h
    have hrec := checkBatchAux_getElem (base + 1) rest h.2 i (by simp at hi; omega)
    rwa [show base + 1 + i = base + (i + 1) by omega] at hrec

theorem checkBatchIndependent_sound {single : List OrderedRedTree} {batched : List (List OrderedRedTree)}
    (hchk : checkBatchIndependent single batched = true) (i : Nat) (hi : i < batched.length)
    (sem : FpSemantics) (inpSingle inpBatched : BatchInput)
    (hinp : ∀ innerIdx, inpSingle 0 innerIdx = inpBatched i innerIdx) :
    single.map (OrderedRedTree.eval sem inpSingle) = batched[i].map (OrderedRedTree.eval sem inpBatched) := by
  simp only [checkBatchIndependent, Bool.and_eq_true] at hchk
  have hlist := checkBatchAux_getElem 0 batched hchk.2 i hi; simp only [Nat.zero_add] at hlist
  exact listCongruentFor_bitExact hlist sem inpSingle inpBatched hinp

theorem reassoc_not_congruent (b1 b2 : Nat) (dt : FpDtype) (fm : FastMathMode) (i0 i1 i2 : Nat) :
    OrderedRedTree.congruentFor b1 b2
      (.bin .fadd dt fm (.bin .fadd dt fm (.leaf b1 i0 dt) (.leaf b1 i1 dt)) (.leaf b1 i2 dt))
      (.bin .fadd dt fm (.leaf b2 i0 dt) (.bin .fadd dt fm (.leaf b2 i1 dt) (.leaf b2 i2 dt))) = false := by
  simp [OrderedRedTree.congruentFor]

theorem crossBatch_leak_not_congruent (b1 b2 bi2 idx : Nat) (dt : FpDtype) (hne : bi2 ≠ b2) :
    OrderedRedTree.congruentFor b1 b2 (.leaf b1 idx dt) (.leaf bi2 idx dt) = false := by
  simp [OrderedRedTree.congruentFor, beq_false_of_ne hne]

def FpDtype.toString : FpDtype → String | .f16 => "f16" | .bf16 => "bf16" | .f32 => "f32"
def FpDtype.ofString? : String → Option FpDtype
  | "f16" | "float16" => some .f16 | "bf16" | "bfloat16" => some .bf16 | "f32" | "float32" => some .f32 | _ => none
def FastMathMode.toString : FastMathMode → String | .strict => "strict" | .fast => "fast" | .contractOnly => "contract_only"
def FastMathMode.ofString? : String → Option FastMathMode
  | "strict" | "" => some .strict | "fast" => some .fast | "contract_only" | "contract" => some .contractOnly | _ => none
def RedBinOp.toString : RedBinOp → String | .fadd => "fadd" | .fmul => "fmul" | .fmax => "fmax" | .fmin => "fmin"
def RedBinOp.ofString? : String → Option RedBinOp
  | "fadd" => some .fadd | "fmul" => some .fmul | "fmax" => some .fmax | "fmin" => some .fmin | _ => none

def OrderedRedTree.toJson : OrderedRedTree → Json
  | .leaf b idx dt => Json.mkObj [("kind", .str "leaf"), ("batch_idx", .num b), ("inner_idx", .num idx), ("dtype", .str dt.toString)]
  | .constBits bits dt => Json.mkObj [("kind", .str "const"), ("bits", .num bits.toNat), ("dtype", .str dt.toString)]
  | .bin op dt fm l r => Json.mkObj [("kind", .str "bin"), ("op", .str op.toString), ("dtype", .str dt.toString),
      ("fast_math", .str fm.toString), ("lhs", l.toJson), ("rhs", r.toJson)]
  | .ffma dt fm a b c => Json.mkObj [("kind", .str "ffma"), ("dtype", .str dt.toString),
      ("fast_math", .str fm.toString), ("a", a.toJson), ("b", b.toJson), ("c", c.toJson)]

private def jsonToNat? : Json → Except String Nat
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat else .error s!"BatchInv: expected non-negative integer, got {n}"
  | other => .error s!"BatchInv: expected non-negative integer, got {other.compress}"

private def optExcept {α : Type} (msg : String) : Option α → Except String α
  | some x => .ok x
  | none => .error msg

private def parseFastMath? (j : Json) : Except String FastMathMode :=
  let fmStr := (j.getObjValAs? String "fast_math").toOption.getD "strict"
  optExcept s!"BatchInv: unknown fast_math {fmStr}" (FastMathMode.ofString? fmStr)

def OrderedRedTree.ofJsonFuel? : Nat → Json → Except String OrderedRedTree
  | 0, _ => .error "BatchInv: tree depth limit exceeded"
  | fuel + 1, j => do
    let kind ← j.getObjValAs? String "kind"
    let dtStr ← j.getObjValAs? String "dtype"
    let dt ← optExcept s!"BatchInv: unknown dtype {dtStr}" (FpDtype.ofString? dtStr)
    match kind with
    | "leaf" => return .leaf (← j.getObjVal? "batch_idx" >>= jsonToNat?) (← j.getObjVal? "inner_idx" >>= jsonToNat?) dt
    | "const" => return .constBits (UInt64.ofNat (← j.getObjVal? "bits" >>= jsonToNat?)) dt
    | "bin" =>
      let opStr ← j.getObjValAs? String "op"
      let op ← optExcept s!"BatchInv: unknown op {opStr}" (RedBinOp.ofString? opStr)
      return .bin op dt (← parseFastMath? j) (← j.getObjVal? "lhs" >>= ofJsonFuel? fuel) (← j.getObjVal? "rhs" >>= ofJsonFuel? fuel)
    | "ffma" =>
      return .ffma dt (← parseFastMath? j) (← j.getObjVal? "a" >>= ofJsonFuel? fuel) (← j.getObjVal? "b" >>= ofJsonFuel? fuel) (← j.getObjVal? "c" >>= ofJsonFuel? fuel)
    | other => .error s!"BatchInv: unknown node kind {other}"

def OrderedRedTree.ofJson? (j : Json) : Except String OrderedRedTree := OrderedRedTree.ofJsonFuel? 1024 j

def checkBatchIndependentJson (j : Json) : Json :=
  let parsed : Except String (List OrderedRedTree × List (List OrderedRedTree)) := do
    let singleArr ← match j.getObjVal? "single_launch" with | .ok (.arr a) => .ok a.toList | _ => .error "BatchInv: missing single_launch array"
    let batchedArr ← match j.getObjVal? "batched_launch" with | .ok (.arr a) => .ok a.toList | _ => .error "BatchInv: missing batched_launch array"
    let single ← singleArr.mapM OrderedRedTree.ofJson?
    let batched ← batchedArr.mapM fun
      | .arr a => a.toList.mapM OrderedRedTree.ofJson?
      | other => .error s!"BatchInv: expected array of trees per batch item, got {other.compress}"
    .ok (single, batched)
  match parsed with
  | .error err => Json.mkObj [("ok", .bool false), ("status", .str "invalid"), ("error", .str err)]
  | .ok (single, batched) =>
    let ok := checkBatchIndependent single batched
    Json.mkObj [("ok", .bool ok), ("status", .str (if ok then "proved_bit_exact" else "not_congruent")),
      ("outputs_per_item", .num single.length), ("batch_size", .num batched.length)]

end AIRLean.Prove.BatchInv
