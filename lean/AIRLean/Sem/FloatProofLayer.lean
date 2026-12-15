import AIRLean.Sem.FloatProofAdd
import AIRLean.Sem.FloatProofDiv
import AIRLean.Sem.FloatProofRem

/-!
# The Apple float arithmetic as IEEE operations and flushes

The arithmetic of the Apple layer of `Sem.Float` (`binop`, `wrapBin`, `sqrt`, `fma`) restated
with the operations of `Sem.FloatSpec` (Lean core's IEEE model): binary16 is IEEE; binary32
flushes its inputs and result when `ftz` (`flush`, a denormal becomes a zero of its sign:
`Apple.unpack_flush`); bfloat16 is the binary32 operation on the widened operands, a denormal or
zero binary32 result giving a zero of its sign and any other the bfloat16 IEEE result (`bfOf`).
The core theorems they rest on are `bin_eq` (every binary operation, binary16, bfloat16 and
binary32) and `bf_bin` (bfloat16 rounded through binary32).
-/

namespace AIRLean.Sem.FloatProof.Layer
open AIRLean.IR (FKind)
open AIRLean.Sem.Float
open AIRLean.Sem.FloatProof

/-- Every binary operation of the IEEE core equals the specification, on every pair of bit
patterns of binary16, bfloat16 and binary32. -/
theorem bin_eq (op : FBin) (k : FKind) (hk : k ≠ .double) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    ieeeBin op k (roundE k) a b = specBin op k a b := by
  cases op
  · exact Add.add_eq k hk a b ha hb
  · exact Add.sub_eq k hk a b ha hb
  · cases k
    · exact half_bin .mul (by simp) a b ha hb
    · exact mul_eq .bfloat (by simp) a b ha hb
    · exact mul_eq .float (by simp) a b ha hb
    · exact absurd rfl hk
  · exact Div.div_eq k hk a b ha hb
  · exact Rem.rem_eq k hk a b ha hb

/-- bfloat16 arithmetic rounded through binary32 (`roundBf`): the binary32 operation on the
widened operands decides whether the result is a zero (denormal or zero) or the bfloat16 IEEE
result. -/
theorem bf_bin (op : FBin) (a b : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    ieeeBin op .bfloat roundBf a b =
      bfOf (specBin op .float (a <<< 16) (b <<< 16)) (specBin op .bfloat a b) := by
  cases op
  · exact Add.bf_add a b ha hb
  · exact Add.bf_sub a b ha hb
  · exact Rem.bf_mul a b ha hb
  · exact Div.bf_div a b ha hb
  · exact Rem.bf_rem a b ha hb

/-- `fadd` ... `frem` of the Apple layer (`binop`), as IEEE operations and flushes; a binary32
result that is `±2^-126` while the exact value is below it is flushed (`tinyFix`). -/
def binopS (op : FBin) (k : FKind) (ftz : Bool) (a b : UInt64) : FRes :=
  match k with
  | .half => ⟨specBin op .half a b, false⟩
  | .float =>
    if ftz then ⟨tinyFix .float (flush .float (specBin op .float (flush .float a) (flush .float b)))
      fun _ => tinyBin op .float (flush .float a) (flush .float b), false⟩
    else ⟨specBin op .float a b, false⟩
  | .bfloat =>
    let a := if ftz then flush .bfloat a else a
    let b := if ftz then flush .bfloat b else b
    ⟨bfOf (specBin op .float (a <<< 16) (b <<< 16)) (specBin op .bfloat a b), false⟩
  | .double => let r := specBin op .double a b; ⟨r, isNaN .double r⟩

theorem binop_eq (op : FBin) (k : FKind) (ftz : Bool) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    binop op k ftz a b = binopS op k ftz a b := by
  cases k
  · simp only [binop, binopS, bin_eq op .half (by decide) a b ha hb]
  · have hfl : ∀ x : UInt64, x.toNat < 2 ^ 16 → (if ftz then flush .bfloat x else x).toNat <
        2 ^ 16 := fun x hx => by split <;> first | exact flush_lt (k := .bfloat) x hx | exact hx
    simp only [binop, binopS]
    rw [bf_bin op _ _ (hfl a ha) (hfl b hb)]
  · simp only [binop, binopS]
    split
    · rw [bin_eq op .float (by decide) _ _ (flush_lt a ha) (flush_lt b hb)]
    · rw [bin_eq op .float (by decide) a b ha hb]
  · rfl

/-- `intrinsics._float_wrap` of a binary operation (`wrapBin`): binary16 and binary32 as `fz32` around
the IEEE operation; bfloat16 through binary32, its inputs not flushed. -/
def wrapBinS (op : FBin) (k : FKind) (ftz : Bool) (a b : UInt64) : FRes :=
  match k with
  | .double => let r := specBin op .double a b; ⟨r, isNaN .double r⟩
  | .bfloat => ⟨bfOf (specBin op .float (a <<< 16) (b <<< 16)) (specBin op .bfloat a b), false⟩
  | k => ⟨fz32 k ftz (specBin op k (fz32 k ftz a) (fz32 k ftz b)), false⟩

theorem wrapBin_eq (op : FBin) (k : FKind) (ftz : Bool) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    wrapBin op k ftz a b = wrapBinS op k ftz a b := by
  cases k
  · simp only [wrapBin, wrapBinS, rndFor]
    rw [bin_eq op .half (by decide) _ _ (fz32_lt ftz a ha) (fz32_lt ftz b hb)]
  · simp only [wrapBin, wrapBinS, rndFor, fz32]
    simp only [show ((FKind.bfloat == FKind.float) = false) from rfl, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [bf_bin op a b ha hb]
  · simp only [wrapBin, wrapBinS, rndFor]
    rw [bin_eq op .float (by decide) _ _ (fz32_lt ftz a ha) (fz32_lt ftz b hb)]
  · rfl

/-- `sqrt` of the Apple layer as IEEE square roots and flushes. -/
def sqrtS (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  match k with
  | .double => let r := FloatSpec.sqrt .double a; ⟨r, isNaN .double r⟩
  | .bfloat => ⟨bfOf (FloatSpec.sqrt .float (a <<< 16)) (FloatSpec.sqrt .bfloat a), false⟩
  | k => ⟨fz32 k ftz (FloatSpec.sqrt k (fz32 k ftz a)), false⟩

theorem sqrt_eq (k : FKind) (ftz : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    Float.sqrt k ftz a = sqrtS k ftz a := by
  cases k
  · simp only [Float.sqrt, sqrtS, rndFor]
    rw [Div.sqrt_eq .half (by decide) _ (fz32_lt ftz a ha)]
  · simp only [Float.sqrt, sqrtS, rndFor, fz32]
    simp only [show ((FKind.bfloat == FKind.float) = false) from rfl, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [Div.bf_sqrt a ha]
  · simp only [Float.sqrt, sqrtS, rndFor]
    rw [Div.sqrt_eq .float (by decide) _ (fz32_lt ftz a ha)]
  · rfl

/-- `fma` of the Apple layer: one IEEE rounding; binary32 flushes its inputs and result (the result
on its exact value, `tinyFix`); bfloat16 is a binary32 fma of the (flushed) widened operands, then
converted to bfloat16 (`Add.fma_bf`), its result flushed on the exact value too. -/
def fmaS (k : FKind) (ftz : Bool) (a b c : UInt64) : FRes :=
  match k with
  | .double => let r := FloatSpec.fma .double a b c; ⟨r, isNaN .double r⟩
  | .half => ⟨FloatSpec.fma .half a b c, false⟩
  | .float =>
    let fl := fun x => if ftz then flush .float x else x
    ⟨tinyFix .float (fl (FloatSpec.fma .float (fl a) (fl b) (fl c)))
      fun _ => ftz && tinyFma .float (fl a) (fl b) (fl c), false⟩
  | .bfloat =>
    let fl := fun x => if ftz then flush .bfloat x else x
    let r32 := FloatSpec.fma .float (fl a <<< 16) (fl b <<< 16) (fl c <<< 16)
    ⟨tinyFix .bfloat (bfOf r32 (FloatSpec.cvt .float .bfloat r32))
      fun _ => tinyFma .bfloat (fl a) (fl b) (fl c), false⟩

theorem fma_eq (k : FKind) (ftz : Bool) (a b c : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) (hc : c.toNat < 2 ^ k.bits) :
    Float.fma k ftz a b c = fmaS k ftz a b c := by
  cases k
  · simp only [Float.fma, fmaS]
    rw [Add.fma_eq .half (by decide) a b c ha hb hc]
  · exact Add.fma_bf ftz a b c ha hb hc
  · have hfl : ∀ x : UInt64, x.toNat < 2 ^ 32 → (if ftz then flush .float x else x).toNat <
        2 ^ 32 := fun x hx => by split <;> first | exact flush_lt (k := .float) x hx | exact hx
    simp only [Float.fma, fmaS]
    simp only [show ((FKind.float == FKind.float) = true) from rfl, Bool.true_or, Bool.and_true]
    rw [Add.fma_eq .float (by decide) _ _ _ (hfl a ha) (hfl b hb) (hfl c hc)]
  · rfl

end AIRLean.Sem.FloatProof.Layer
