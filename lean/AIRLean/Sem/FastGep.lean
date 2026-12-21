import AIRLean.Sem.Concrete

/-!
# A GEP without big numbers (speed)

`Concrete.gep` sign-extends an index with `2 ^ w` and wraps the offset modulo `2 ^ 64`, both
big numbers for 64-bit indices (a GMP allocation per GEP; the stage B finder runs a GEP every
few steps). `gep` here reads a 64-bit index through `Int64` and skips the wrap of an offset that
is already a signed 64-bit number; `gep_eq` proves it is `Concrete.gep`, so the finder uses it
in `Concrete.ops`' place (`ops`).
-/

namespace AIRLean.Sem.FastGep
open AIRLean.IR AIRLean.Sem

/-- `sextIdx`, a 64-bit index through `Int64`. -/
@[inline] def sext (w : Nat) (b : UInt64) : Int :=
  if w = 64 then b.toInt64.toInt else sextIdx w b

theorem sext_eq (w : Nat) (b : UInt64) : sext w b = sextIdx w b := by
  unfold sext
  split
  · subst_vars
    have hm : b &&& mask 64 = b := by
      apply UInt64.eq_of_toBitVec_eq
      show b.toBitVec &&& BitVec.allOnes 64 = b.toBitVec
      exact BitVec.and_allOnes
    unfold sextIdx
    simp only [hm]
    rw [Int64.toInt, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond]
    have hb := b.toNat_lt
    simp only [UInt64.toNat_toBitVec]
    split <;> split <;> omega
  · rfl

/-- The allocation size of `i8` (the element of `flatGeps`' byte arrays). -/
def i8Alloc (L : Layout) : Nat := roundUp 1 (alignFor L.intAlign 8)

/-- `(L.infoF fuel t).alloc` (`allocF_eq`) with `a8` for `i8`'s, without the layout's tables
for floats, pointers, `i8` and arrays of them. -/
def allocF (L : Layout) (a8 : Nat) : Nat → Ty → R Nat
  | 0, _ => .error (.unsupported "layout: type nesting too deep")
  | fuel + 1, t =>
    match t with
    | .float k => pure (k.bits / 8)
    | .ptr .. => pure 8
    | .int 8 => pure a8
    | .arr n e => do return (← allocF L a8 fuel e) * n
    | t => do return (← L.infoF (fuel + 1) t).alloc

theorem allocF_eq (L : Layout) : ∀ fuel t,
    allocF L (i8Alloc L) fuel t = (do return (← L.infoF fuel t).alloc)
  | 0, _ => rfl
  | fuel + 1, t => by
    unfold allocF
    split
    · rfl
    · rfl
    · rfl
    · simp only [allocF_eq L fuel, Layout.infoF, bind_assoc, pure_bind]
    · rfl

/-- `Layout.gepRest` with `sext` and `allocF`. -/
def gepRest (L : Layout) (a8 : Nat) : Nat → Ty → List (Nat × UInt64) → R Int
  | _, _, [] => pure 0
  | 0, _, _ => .error (.unsupported "GEP: type nesting too deep")
  | fuel + 1, t, (w, b) :: rest =>
    match L.resolve t with
    | .struct fs packed => do
      let k := (b &&& mask w).toNat
      match fs[k]? with
      | some f => do
        let offs ← L.fieldOffsets fs packed
        let o := offs.getD k 0
        return o + (← gepRest L a8 fuel f rest)
      | none => .error (.unsupported s!"GEP: struct index {k} out of range")
    | .arr _ e => do
      let s ← allocF L a8 layoutFuel e
      return sext w b * s + (← gepRest L a8 fuel e rest)
    | .vec _ e =>
      match L.resolve e with
      | .int 1 => .error (.unsupported "GEP into bit-packed <n x i1> vector")
      | _ => do
        let s := (← L.info e).size
        return sext w b * s + (← gepRest L a8 fuel e rest)
    | t' => .error (.unsupported s!"GEP into non-aggregate {repr t'}")

theorem gepRest_eq (L : Layout) : ∀ fuel t is,
    gepRest L (i8Alloc L) fuel t is = L.gepRest fuel t is
  | _, _, [] => by simp [gepRest, Layout.gepRest]
  | 0, _, _ :: _ => by simp [gepRest, Layout.gepRest]
  | fuel + 1, t, (w, b) :: rest => by
    simp only [gepRest, Layout.gepRest, sext_eq, gepRest_eq L fuel, allocF_eq, Layout.info,
      bind_assoc, pure_bind]
    rfl

/-- `Concrete.wrap64`, without the modulo when `d` is a signed 64-bit number already. -/
@[inline] def wrap (d : Int) : Int :=
  if -2 ^ 62 ≤ d ∧ d < 2 ^ 62 then d else Concrete.wrap64 d

theorem wrap_eq (d : Int) : wrap d = Concrete.wrap64 d := by
  unfold wrap Concrete.wrap64
  split
  · simp only
    split <;> omega
  · rfl

def gepOffset (L : Layout) (a8 : Nat) (srcTy : Ty) : List (Nat × UInt64) → R Int
  | [] => pure 0
  | (w, b) :: rest => do
    let s ← allocF L a8 layoutFuel srcTy
    return sext w b * s + (← gepRest L a8 layoutFuel srcTy rest)

theorem gepOffset_eq (L : Layout) (srcTy : Ty) (is : List (Nat × UInt64)) :
    gepOffset L (i8Alloc L) srcTy is = L.gepOffset srcTy is := by
  cases is with
  | nil => rfl
  | cons x rest =>
    obtain ⟨w, b⟩ := x
    simp only [gepOffset, Layout.gepOffset, sext_eq, gepRest_eq, allocF_eq, Layout.info,
      bind_assoc, pure_bind]

def gep1 (L : Layout) (a8 : Nat) (src : Ty) (b : Val) (idx : Array Val) : R Val := do
  let .ptr as p := b | Concrete.unsup "getelementptr base"
  let is ← idx.toList.mapM fun
    | .int w x => if Concrete.okW w then pure (w, x) else Concrete.unsup s!"GEP index i{w}"
    | .wide w lo _ => if okWide w then pure (64, lo) else Concrete.unsup s!"GEP index i{w}"
    | _ => Concrete.unsup "vector or non-integer GEP index"
  let d ← gepOffset L a8 src is
  pure (.ptr as ⟨p.alloc, p.off + wrap d⟩)

theorem gep1_eq (L : Layout) (src : Ty) (b : Val) (idx : Array Val) :
    gep1 L (i8Alloc L) src b idx = Concrete.gep1 L src b idx := by
  unfold gep1 Concrete.gep1
  simp only [gepOffset_eq, wrap_eq]
  rfl

def gep (L : Layout) (a8 : Nat) (src : Ty) (b : Val) (idx : Array Val) : R Val :=
  Concrete.gepWith (gep1 L a8) src b idx

theorem gep_eq (L : Layout) (src : Ty) (b : Val) (idx : Array Val) :
    gep L (i8Alloc L) src b idx = Concrete.gep L src b idx := by
  unfold gep Concrete.gep
  have hf : gep1 L (i8Alloc L) = Concrete.gep1 L := by
    funext s b0 i0; exact gep1_eq L s b0 i0
  rw [hf]

/-- `Concrete.ops` with this GEP (equal by `gep_eq`). -/
def ops (L : Layout) (ftz : Bool) : Ops Concrete.Priv :=
  let a8 := i8Alloc L
  { Concrete.ops L ftz with gep := fun src _ b idx => gep L a8 src b idx }

theorem ops_gep (L : Layout) (ftz : Bool) :
    (ops L ftz).gep = (Concrete.ops L ftz).gep := by
  funext src fl b idx
  simp only [ops, gep_eq]
  rfl

end AIRLean.Sem.FastGep
