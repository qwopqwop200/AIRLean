import Lean.Data.Json

/-!
# Pure-Lean Ordered Non-Associative FP Reduction-Tree Independence Checker (`AIRLean.Prove.BatchInv`)

Verifies batch-size invariance (e.g. `B = 1` vs `B = k`) **without assuming floating-point
associativity or commutativity**:

* `OrderedRedTree`: ordered reduction tree with leaf loads indexed by `(batchIdx, innerIdx)`,
  constant bit patterns, ordered binary FP ops (`fadd`, `fmul`, `fmax`, `fmin`), and ordered
  ternary `ffma`, each carrying explicit `FpDtype` (`f16`, `bf16`, `f32`) and `FastMathMode`
  (`strict`, `fast`, `contractOnly`) tags.
* `FpSemantics`: completely arbitrary deterministic bit-level IEEE-754 operator semantics per
  `(op, dtype, fastMathMode)` — NO associativity, commutativity, or distributivity laws assumed!
* `OrderedRedTree.congruentFor b1 b2 t1 t2`: checks structural congruence of `t1` (reading batch
  item `b1`) and `t2` (reading batch item `b2`) — rejecting reassociation, operand swaps, dtype
  changes, fast-math mode changes, and cross-batch data leaks.
* `checkBatchIndependent`: verifies that for every batch item `i` in a `B = k` launch, its
  output reduction trees are structurally congruent to the `B = 1` launch's trees.

## Headline theorems
* `orderedRedTree_congruent_bitExact` — congruent ordered reduction trees on identical bit-pattern
  inputs evaluate to **bit-for-bit identical** IEEE FP outputs under EVERY `FpSemantics`.
* `checkBatchIndependent_sound` — `checkBatchIndependent single batched = true` guarantees
  bit-for-bit output equality between `B = 1` and every batch item `i` of `B = k`.
* `reassoc_not_congruent` — reassociated `(a + b) + c` vs `a + (b + c)` is rejected.
* `crossBatch_leak_not_congruent` — reading from a different batch index `b2' ≠ b2` is rejected.
-/

namespace AIRLean.Prove.BatchInv

open Lean

/-- Explicit floating-point element dtype tag on reduction-tree operations. -/
inductive FpDtype where
  | f16
  | bf16
  | f32
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Explicit fast-math / contraction tag on reduction-tree operations. -/
inductive FastMathMode where
  | strict
  | fast
  | contractOnly
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Ordered non-associative binary FP reduction operators. -/
inductive RedBinOp where
  | fadd
  | fmul
  | fmax
  | fmin
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Ordered non-associative FP reduction tree.
Leaf loads are indexed by `(batchIdx, innerIdx)`. Every operation preserves explicit operand
order, `FpDtype`, and `FastMathMode` tags so any reassociation, operand permutation, precision
change, or fast-math change is structurally visible. -/
inductive OrderedRedTree where
  | leaf (batchIdx : Nat) (innerIdx : Nat) (dt : FpDtype)
  | constBits (bits : UInt64) (dt : FpDtype)
  | bin (op : RedBinOp) (dt : FpDtype) (fm : FastMathMode) (lhs rhs : OrderedRedTree)
  | ffma (dt : FpDtype) (fm : FastMathMode) (a b c : OrderedRedTree)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Arbitrary deterministic bit-level IEEE-754 operator semantics (NO associativity, commutativity,
or distributivity assumed!). -/
structure FpSemantics where
  evalBin : RedBinOp → FpDtype → FastMathMode → UInt64 → UInt64 → UInt64
  evalFma : FpDtype → FastMathMode → UInt64 → UInt64 → UInt64 → UInt64

/-- Raw bit-pattern input tensor indexed by `(batchIdx, innerIdx)`. -/
abbrev BatchInput := Nat → Nat → UInt64

/-- Evaluate an `OrderedRedTree` to exact output bits under arbitrary `sem : FpSemantics`. -/
def OrderedRedTree.eval (sem : FpSemantics) (inp : BatchInput) : OrderedRedTree → UInt64
  | .leaf bIdx innerIdx _ => inp bIdx innerIdx
  | .constBits bits _ => bits
  | .bin op dt fm l r => sem.evalBin op dt fm (l.eval sem inp) (r.eval sem inp)
  | .ffma dt fm a b c => sem.evalFma dt fm (a.eval sem inp) (b.eval sem inp) (c.eval sem inp)

/-- Structural congruence between tree `t1` (expected to read only batch item `b1`) and tree `t2`
(expected to read only batch item `b2`). Rejects reassociation, operand reordering, dtype/fast-math
mismatches, and cross-batch reads. -/
def OrderedRedTree.congruentFor (b1 b2 : Nat) : OrderedRedTree → OrderedRedTree → Bool
  | .leaf bi1 idx1 dt1, .leaf bi2 idx2 dt2 =>
    bi1 == b1 && bi2 == b2 && idx1 == idx2 && dt1 == dt2
  | .constBits bits1 dt1, .constBits bits2 dt2 =>
    bits1 == bits2 && dt1 == dt2
  | .bin op1 dt1 fm1 l1 r1, .bin op2 dt2 fm2 l2 r2 =>
    op1 == op2 && dt1 == dt2 && fm1 == fm2 &&
      congruentFor b1 b2 l1 l2 && congruentFor b1 b2 r1 r2
  | .ffma dt1 fm1 a1 b1' c1, .ffma dt2 fm2 a2 b2' c2 =>
    dt1 == dt2 && fm1 == fm2 &&
      congruentFor b1 b2 a1 a2 && congruentFor b1 b2 b1' b2' && congruentFor b1 b2 c1 c2
  | _, _ => false

/-- Check two output-tree lists elementwise for batch congruence `(b1, b2)`. -/
def listCongruentFor (b1 b2 : Nat) : List OrderedRedTree → List OrderedRedTree → Bool
  | [], [] => true
  | t1 :: ts1, t2 :: ts2 => t1.congruentFor b1 b2 t2 && listCongruentFor b1 b2 ts1 ts2
  | _, _ => false

private def checkBatchAux (single : List OrderedRedTree) : Nat → List (List OrderedRedTree) → Bool
  | _, [] => true
  | i, itemTrees :: rest =>
    listCongruentFor 0 i single itemTrees && checkBatchAux single (i + 1) rest

/-- Pure-Lean batch-independence checker: verifies that a batched launch `batchedLaunch` (where
entry `i` is the list of output reduction trees for batch item `i`) is structurally congruent on
every batch item `i` to the `B = 1` launch `singleLaunch` (which reads batch item `0`). -/
def checkBatchIndependent (singleLaunch : List OrderedRedTree)
    (batchedLaunch : List (List OrderedRedTree)) : Bool :=
  !singleLaunch.isEmpty && !batchedLaunch.isEmpty && checkBatchAux singleLaunch 0 batchedLaunch

/-! ## Bit-exactness & batch-independence soundness theorems -/

private theorem fpDtype_beq_iff (a b : FpDtype) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem fastMathMode_beq_iff (a b : FastMathMode) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem redBinOp_beq_iff (a b : RedBinOp) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- **Bit-exact ordered reduction-tree congruence (`orderedRedTree_congruent_bitExact`)**:
if `t1` and `t2` are structurally congruent for batch indices `(b1, b2)` and the two launches
present identical raw bit-pattern inputs for `(b1, b2)`, then `t1` and `t2` produce
**bit-for-bit identical** outputs under EVERY `FpSemantics` — with ZERO FP associativity or
commutativity assumptions! -/
theorem orderedRedTree_congruent_bitExact {b1 b2 : Nat} {t1 t2 : OrderedRedTree}
    (hcong : t1.congruentFor b1 b2 t2 = true)
    (sem : FpSemantics) (inp1 inp2 : BatchInput)
    (hinp : ∀ innerIdx, inp1 b1 innerIdx = inp2 b2 innerIdx) :
    t1.eval sem inp1 = t2.eval sem inp2 := by
  induction t1 generalizing t2 with
  | leaf bi1 idx1 dt1 =>
    cases t2 with
    | leaf bi2 idx2 dt2 =>
      simp only [OrderedRedTree.congruentFor, Bool.and_eq_true, beq_iff_eq] at hcong
      obtain ⟨⟨⟨hbi1, hbi2⟩, hidx⟩, _⟩ := hcong
      subst hbi1; subst hbi2; subst hidx
      simp only [OrderedRedTree.eval]
      exact hinp idx1
    | constBits _ _ => cases hcong
    | bin _ _ _ _ _ => cases hcong
    | ffma _ _ _ _ _ => cases hcong
  | constBits bits1 dt1 =>
    cases t2 with
    | constBits bits2 dt2 =>
      simp only [OrderedRedTree.congruentFor, Bool.and_eq_true, beq_iff_eq] at hcong
      obtain ⟨hbits, _⟩ := hcong
      subst hbits
      rfl
    | leaf _ _ _ => cases hcong
    | bin _ _ _ _ _ => cases hcong
    | ffma _ _ _ _ _ => cases hcong
  | bin op1 dt1 fm1 l1 r1 ihl ihr =>
    cases t2 with
    | bin op2 dt2 fm2 l2 r2 =>
      simp only [OrderedRedTree.congruentFor, Bool.and_eq_true,
        redBinOp_beq_iff, fpDtype_beq_iff, fastMathMode_beq_iff] at hcong
      obtain ⟨⟨⟨⟨hop, hdt⟩, hfm⟩, hl⟩, hr⟩ := hcong
      subst hop; subst hdt; subst hfm
      simp only [OrderedRedTree.eval]
      rw [ihl hl, ihr hr]
    | leaf _ _ _ => cases hcong
    | constBits _ _ => cases hcong
    | ffma _ _ _ _ _ => cases hcong
  | ffma dt1 fm1 a1 b1' c1 iha ihb ihc =>
    cases t2 with
    | ffma dt2 fm2 a2 b2' c2 =>
      simp only [OrderedRedTree.congruentFor, Bool.and_eq_true,
        fpDtype_beq_iff, fastMathMode_beq_iff] at hcong
      obtain ⟨⟨⟨⟨hdt, hfm⟩, ha⟩, hb⟩, hc⟩ := hcong
      subst hdt; subst hfm
      simp only [OrderedRedTree.eval]
      rw [iha ha, ihb hb, ihc hc]
    | leaf _ _ _ => cases hcong
    | constBits _ _ => cases hcong
    | bin _ _ _ _ _ => cases hcong

private theorem listCongruentFor_bitExact {b1 b2 : Nat} :
    ∀ {xs ys : List OrderedRedTree},
      listCongruentFor b1 b2 xs ys = true →
      ∀ (sem : FpSemantics) (inp1 inp2 : BatchInput),
        (∀ idx, inp1 b1 idx = inp2 b2 idx) →
        xs.map (OrderedRedTree.eval sem inp1) = ys.map (OrderedRedTree.eval sem inp2)
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _, _ => by cases h
  | x :: xs, y :: ys, h, sem, inp1, inp2, hinp => by
    simp only [listCongruentFor, Bool.and_eq_true] at h
    simp only [List.map_cons]
    rw [orderedRedTree_congruent_bitExact h.1 sem inp1 inp2 hinp,
      listCongruentFor_bitExact h.2 sem inp1 inp2 hinp]

private theorem checkBatchAux_getElem {single : List OrderedRedTree} :
    ∀ (base : Nat) (batched : List (List OrderedRedTree)),
      checkBatchAux single base batched = true →
      ∀ (i : Nat) (hi : i < batched.length),
        listCongruentFor 0 (base + i) single batched[i] = true
  | _, [], _, _, hi => by cases hi
  | base, item :: rest, h, 0, _ => by
    simp only [checkBatchAux, Bool.and_eq_true] at h
    simpa [Nat.add_zero] using h.1
  | base, item :: rest, h, i + 1, hi => by
    simp only [checkBatchAux, Bool.and_eq_true] at h
    have hrec := checkBatchAux_getElem (base + 1) rest h.2 i (by simp at hi; omega)
    have hadd : base + 1 + i = base + (i + 1) := by omega
    rw [hadd] at hrec
    exact hrec

/-- **Soundness of `checkBatchIndependent`**: if `checkBatchIndependent single batched = true`,
then for EVERY batch item `i < batched.length`, EVERY `sem : FpSemantics`, and ANY inputs where
`B = 1` input `inpSingle 0` equals `B = k` input `inpBatched i` bit-for-bit, the evaluated
output bit vectors are **bit-for-bit identical** without assuming FP associativity! -/
theorem checkBatchIndependent_sound {single : List OrderedRedTree}
    {batched : List (List OrderedRedTree)}
    (hchk : checkBatchIndependent single batched = true)
    (i : Nat) (hi : i < batched.length)
    (sem : FpSemantics) (inpSingle inpBatched : BatchInput)
    (hinp : ∀ innerIdx, inpSingle 0 innerIdx = inpBatched i innerIdx) :
    single.map (OrderedRedTree.eval sem inpSingle) =
      batched[i].map (OrderedRedTree.eval sem inpBatched) := by
  unfold checkBatchIndependent at hchk
  simp only [Bool.and_eq_true] at hchk
  have hlist := checkBatchAux_getElem 0 batched hchk.2 i hi
  simp only [Nat.zero_add] at hlist
  exact listCongruentFor_bitExact hlist sem inpSingle inpBatched hinp

/-- Negative guard: reassociating `(a + b) + c` into `a + (b + c)` is NEVER accepted as congruent. -/
theorem reassoc_not_congruent (b1 b2 : Nat) (dt : FpDtype) (fm : FastMathMode)
    (i0 i1 i2 : Nat) :
    OrderedRedTree.congruentFor b1 b2
      (.bin .fadd dt fm (.bin .fadd dt fm (.leaf b1 i0 dt) (.leaf b1 i1 dt)) (.leaf b1 i2 dt))
      (.bin .fadd dt fm (.leaf b2 i0 dt) (.bin .fadd dt fm (.leaf b2 i1 dt) (.leaf b2 i2 dt))) =
      false := by
  simp [OrderedRedTree.congruentFor]

/-- Negative guard: a cross-batch read (`bi2 ≠ b2`) is NEVER accepted as congruent. -/
theorem crossBatch_leak_not_congruent (b1 b2 bi2 idx : Nat) (dt : FpDtype) (hne : bi2 ≠ b2) :
    OrderedRedTree.congruentFor b1 b2 (.leaf b1 idx dt) (.leaf bi2 idx dt) = false := by
  have hbf : (bi2 == b2) = false := beq_false_of_ne hne
  simp [OrderedRedTree.congruentFor, hbf]

/-! ## JSON Codecs -/

def FpDtype.toString : FpDtype → String
  | .f16 => "f16"
  | .bf16 => "bf16"
  | .f32 => "f32"

def FpDtype.ofString? : String → Option FpDtype
  | "f16" | "float16" => some .f16
  | "bf16" | "bfloat16" => some .bf16
  | "f32" | "float32" => some .f32
  | _ => none

def FastMathMode.toString : FastMathMode → String
  | .strict => "strict"
  | .fast => "fast"
  | .contractOnly => "contract_only"

def FastMathMode.ofString? : String → Option FastMathMode
  | "strict" | "" => some .strict
  | "fast" => some .fast
  | "contract_only" | "contract" => some .contractOnly
  | _ => none

def RedBinOp.toString : RedBinOp → String
  | .fadd => "fadd"
  | .fmul => "fmul"
  | .fmax => "fmax"
  | .fmin => "fmin"

def RedBinOp.ofString? : String → Option RedBinOp
  | "fadd" => some .fadd
  | "fmul" => some .fmul
  | "fmax" => some .fmax
  | "fmin" => some .fmin
  | _ => none

def OrderedRedTree.toJson : OrderedRedTree → Json
  | .leaf b idx dt =>
    Json.mkObj [
      ("kind", .str "leaf"),
      ("batch_idx", .num b),
      ("inner_idx", .num idx),
      ("dtype", .str dt.toString)
    ]
  | .constBits bits dt =>
    Json.mkObj [
      ("kind", .str "const"),
      ("bits", .num bits.toNat),
      ("dtype", .str dt.toString)
    ]
  | .bin op dt fm l r =>
    Json.mkObj [
      ("kind", .str "bin"),
      ("op", .str op.toString),
      ("dtype", .str dt.toString),
      ("fast_math", .str fm.toString),
      ("lhs", l.toJson),
      ("rhs", r.toJson)
    ]
  | .ffma dt fm a b c =>
    Json.mkObj [
      ("kind", .str "ffma"),
      ("dtype", .str dt.toString),
      ("fast_math", .str fm.toString),
      ("a", a.toJson),
      ("b", b.toJson),
      ("c", c.toJson)
    ]

private def jsonToNat? : Json → Except String Nat
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"BatchInv: expected non-negative integer, got {n}"
  | other => .error s!"BatchInv: expected non-negative integer, got {other.compress}"

/-- Fuel-bounded total parser for `OrderedRedTree` (zero `partial def`). -/
def OrderedRedTree.ofJsonFuel? : Nat → Json → Except String OrderedRedTree
  | 0, _ => .error "BatchInv: tree depth limit exceeded"
  | fuel + 1, j => do
    let kind ← j.getObjValAs? String "kind"
    let dtStr ← j.getObjValAs? String "dtype"
    let some dt := FpDtype.ofString? dtStr
      | .error s!"BatchInv: unknown dtype {dtStr}"
    match kind with
    | "leaf" =>
      let bIdx ← j.getObjVal? "batch_idx" >>= jsonToNat?
      let innerIdx ← j.getObjVal? "inner_idx" >>= jsonToNat?
      .ok (.leaf bIdx innerIdx dt)
    | "const" =>
      let bitsNat ← j.getObjVal? "bits" >>= jsonToNat?
      .ok (.constBits (UInt64.ofNat bitsNat) dt)
    | "bin" =>
      let opStr ← j.getObjValAs? String "op"
      let some op := RedBinOp.ofString? opStr
        | .error s!"BatchInv: unknown op {opStr}"
      let fmStr := (j.getObjValAs? String "fast_math").toOption.getD "strict"
      let some fm := FastMathMode.ofString? fmStr
        | .error s!"BatchInv: unknown fast_math {fmStr}"
      let lhs ← j.getObjVal? "lhs" >>= OrderedRedTree.ofJsonFuel? fuel
      let rhs ← j.getObjVal? "rhs" >>= OrderedRedTree.ofJsonFuel? fuel
      .ok (.bin op dt fm lhs rhs)
    | "ffma" =>
      let fmStr := (j.getObjValAs? String "fast_math").toOption.getD "strict"
      let some fm := FastMathMode.ofString? fmStr
        | .error s!"BatchInv: unknown fast_math {fmStr}"
      let a ← j.getObjVal? "a" >>= OrderedRedTree.ofJsonFuel? fuel
      let b ← j.getObjVal? "b" >>= OrderedRedTree.ofJsonFuel? fuel
      let c ← j.getObjVal? "c" >>= OrderedRedTree.ofJsonFuel? fuel
      .ok (.ffma dt fm a b c)
    | other => .error s!"BatchInv: unknown node kind {other}"

def OrderedRedTree.ofJson? (j : Json) : Except String OrderedRedTree :=
  OrderedRedTree.ofJsonFuel? 1024 j

private def parseTreeList : List Json → Except String (List OrderedRedTree)
  | [] => .ok []
  | j :: rest => do
    let t ← OrderedRedTree.ofJson? j
    let ts ← parseTreeList rest
    .ok (t :: ts)

private def parseBatchList : List Json → Except String (List (List OrderedRedTree))
  | [] => .ok []
  | (.arr a) :: rest => do
    let ts ← parseTreeList a.toList
    let more ← parseBatchList rest
    .ok (ts :: more)
  | other :: _ => .error s!"BatchInv: expected array of trees per batch item, got {other.compress}"

/-- JSON entrypoint for checking batch independence (`B = 1` vs `B = k`). -/
def checkBatchIndependentJson (j : Json) : Json :=
  let parsed : Except String (List OrderedRedTree × List (List OrderedRedTree)) := do
    let singleArr ← match j.getObjVal? "single_launch" with
      | .ok (.arr a) => .ok a.toList
      | _ => .error "BatchInv: missing single_launch array"
    let batchedArr ← match j.getObjVal? "batched_launch" with
      | .ok (.arr a) => .ok a.toList
      | _ => .error "BatchInv: missing batched_launch array"
    let single ← parseTreeList singleArr
    let batched ← parseBatchList batchedArr
    .ok (single, batched)
  match parsed with
  | .error err =>
    Json.mkObj [("ok", .bool false), ("status", .str "invalid"), ("error", .str err)]
  | .ok (single, batched) =>
    let ok := checkBatchIndependent single batched
    Json.mkObj [
      ("ok", .bool ok),
      ("status", .str (if ok then "proved_bit_exact" else "not_congruent")),
      ("outputs_per_item", .num single.length),
      ("batch_size", .num batched.length)
    ]

end AIRLean.Prove.BatchInv
