import AIRLean.Sem.Concrete

/-!
# A GEP without big numbers (speed)

Avoids GMP allocations on 64-bit GEP indices and already-signed offsets; `gep_eq` proves equality
with `Concrete.gep`.
-/

namespace AIRLean.Sem.FastGep
open AIRLean.IR AIRLean.Sem

@[inline] def sext (w : Nat) (b : UInt64) : Int :=
  if w = 64 then b.toInt64.toInt else sextIdx w b

theorem sext_eq (w : Nat) (b : UInt64) : sext w b = sextIdx w b := by
  unfold sext; split
  · subst_vars
    have hm : b &&& mask 64 = b := UInt64.eq_of_toBitVec_eq BitVec.and_allOnes
    have hb := b.toNat_lt
    unfold sextIdx; simp only [hm, Int64.toInt, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
    split <;> split <;> omega
  · rfl

def i8Alloc (L : Layout) : Nat := roundUp 1 (alignFor L.intAlign 8)

def allocF (L : Layout) (a8 : Nat) : Nat → Ty → R Nat
  | 0, _ => .error (.unsupported "layout: type nesting too deep")
  | fuel + 1, t => match t with
    | .float k => pure (k.bits / 8)
    | .ptr .. => pure 8
    | .int 8 => pure a8
    | .arr n e => do return (← allocF L a8 fuel e) * n
    | t => do return (← L.infoF (fuel + 1) t).alloc

theorem allocF_eq (L : Layout) : ∀ fuel t, allocF L (i8Alloc L) fuel t = (do return (← L.infoF fuel t).alloc)
  | 0, _ => rfl
  | fuel + 1, t => by
    unfold allocF; split <;> try rfl
    simp only [allocF_eq L fuel, Layout.infoF, bind_assoc, pure_bind]

def gepRest (L : Layout) (a8 : Nat) : Nat → Ty → List (Nat × UInt64) → R Int
  | _, _, [] => pure 0
  | 0, _, _ => .error (.unsupported "GEP: type nesting too deep")
  | fuel + 1, t, (w, b) :: rest =>
    match L.resolve t with
    | .struct fs packed => do
      let k := (b &&& mask w).toNat
      match fs[k]? with
      | some f => return (← L.fieldOffsets fs packed).getD k 0 + (← gepRest L a8 fuel f rest)
      | none => .error (.unsupported s!"GEP: struct index {k} out of range")
    | .arr _ e => do return sext w b * (← allocF L a8 layoutFuel e) + (← gepRest L a8 fuel e rest)
    | .vec _ e => match L.resolve e with
      | .int 1 => .error (.unsupported "GEP into bit-packed <n x i1> vector")
      | _ => do return sext w b * (← L.info e).size + (← gepRest L a8 fuel e rest)
    | t' => .error (.unsupported s!"GEP into non-aggregate {repr t'}")

theorem gepRest_eq (L : Layout) : ∀ fuel t is, gepRest L (i8Alloc L) fuel t is = L.gepRest fuel t is
  | _, _, [] => by simp [gepRest, Layout.gepRest]
  | 0, _, _ :: _ => by simp [gepRest, Layout.gepRest]
  | fuel + 1, t, (w, b) :: rest => by
    simp only [gepRest, Layout.gepRest, sext_eq, gepRest_eq L fuel, allocF_eq, Layout.info, bind_assoc, pure_bind]; rfl

@[inline] def wrap (d : Int) : Int :=
  if -2 ^ 62 ≤ d ∧ d < 2 ^ 62 then d else Concrete.wrap64 d

theorem wrap_eq (d : Int) : wrap d = Concrete.wrap64 d := by
  unfold wrap Concrete.wrap64; split; simp only; split <;> omega; rfl

def gepOffset (L : Layout) (a8 : Nat) (srcTy : Ty) : List (Nat × UInt64) → R Int
  | [] => pure 0
  | (w, b) :: rest => do return sext w b * (← allocF L a8 layoutFuel srcTy) + (← gepRest L a8 layoutFuel srcTy rest)

theorem gepOffset_eq (L : Layout) (srcTy : Ty) : ∀ is, gepOffset L (i8Alloc L) srcTy is = L.gepOffset srcTy is
  | [] => rfl
  | _ :: _ => by simp only [gepOffset, Layout.gepOffset, sext_eq, gepRest_eq, allocF_eq, Layout.info, bind_assoc, pure_bind]

def gep1 (L : Layout) (a8 : Nat) (src : Ty) (b : Val) (idx : Array Val) : R Val := do
  let .ptr as p := b | Concrete.unsup "getelementptr base"
  let is ← idx.toList.mapM fun
    | .int w x => if Concrete.okW w then pure (w, x) else Concrete.unsup s!"GEP index i{w}"
    | .wide w lo _ => if okWide w then pure (64, lo) else Concrete.unsup s!"GEP index i{w}"
    | _ => Concrete.unsup "vector or non-integer GEP index"
  pure (.ptr as ⟨p.alloc, p.off + wrap (← gepOffset L a8 src is)⟩)

theorem gep1_eq (L : Layout) (src : Ty) (b : Val) (idx : Array Val) :
    gep1 L (i8Alloc L) src b idx = Concrete.gep1 L src b idx := by
  unfold gep1 Concrete.gep1; simp only [gepOffset_eq, wrap_eq]; rfl

private def isVecVal : Val → Bool
  | .vec _ | .poison (.vec _ _) => true
  | _ => false

private theorem vecLen_none_of_not_vec (xs : Array Val) (h : xs.any isVecVal = false) :
    Int.V.vecLen xs = none := by
  unfold Int.V.vecLen
  have hall : ∀ v ∈ xs, isVecVal v = false := by
    intro v hv
    cases ht : isVecVal v with
    | false => rfl
    | true =>
      have hany : xs.any isVecVal = true := Array.any_eq_true.2 (by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hv
        exact ⟨i, hi, ht⟩)
      rw [h] at hany; cases hany
  rw [Array.findSome?_eq_none_iff]
  intro a ha
  have hfa := hall a ha
  cases a with
  | vec _ => simp [isVecVal] at hfa
  | poison ty =>
    cases ty with
    | vec _ _ => simp [isVecVal] at hfa
    | _ => rfl
  | _ => rfl

def gep (L : Layout) (a8 : Nat) (src : Ty) (b : Val) (idx : Array Val) : R Val :=
  match b with
  | .ptr as p =>
    if h : idx.size = 1 then
      match idx[0] with
      | .int w x =>
        if Concrete.okW w then do
          let sz ← allocF L a8 layoutFuel src
          pure (.ptr as ⟨p.alloc, p.off + wrap (sext w x * sz)⟩)
        else Concrete.gepWith (gep1 L a8) src b idx
      | _ => Concrete.gepWith (gep1 L a8) src b idx
    else if !idx.any isVecVal then gep1 L a8 src b idx
    else Concrete.gepWith (gep1 L a8) src b idx
  | _ => Concrete.gepWith (gep1 L a8) src b idx

theorem gep_eq (L : Layout) (src : Ty) (b : Val) (idx : Array Val) :
    gep L (i8Alloc L) src b idx = Concrete.gep L src b idx := by
  have h1 : gep1 L (i8Alloc L) = Concrete.gep1 L :=
    funext fun s => funext fun b0 => funext (gep1_eq L s b0)
  unfold gep Concrete.gep
  cases b with
  | ptr as p =>
    dsimp only
    split
    · next hsz =>
      cases h0 : idx[0] with
      | int w x =>
        dsimp only
        split
        · next hok =>
          have hidx : idx = #[.int w x] := by
            apply Array.ext (by simp [hsz])
            intro i hi _
            have hi0 : i = 0 := by omega
            subst hi0; simpa using h0
          subst hidx
          have hvl : Int.V.vecLen (#[Val.ptr as p] ++ #[Val.int w x]) = none := by
            apply vecLen_none_of_not_vec; simp [isVecVal]
          unfold Concrete.gepWith; rw [hvl, ← h1]
          unfold gep1 gepOffset gepRest
          simp only [List.toList_toArray, List.mapM_cons, List.mapM_nil, hok, ↓reduceIte,
            pure_bind, bind_assoc, Int.add_zero]
        · rw [h1]
      | _ => rw [h1]
    · split
      · next hnv =>
        have hnv' : idx.any isVecVal = false := by simpa using hnv
        have hvl : Int.V.vecLen (#[Val.ptr as p] ++ idx) = none := by
          apply vecLen_none_of_not_vec
          rw [Array.any_append]
          simp [isVecVal, hnv']
        unfold Concrete.gepWith; rw [hvl, h1]
      · rw [h1]
  | _ => rw [h1]

def ops (L : Layout) (ftz : Bool) : Ops Concrete.Priv :=
  let a8 := i8Alloc L
  { Concrete.ops L ftz with gep := fun src _ b idx => gep L a8 src b idx }

theorem ops_gep (L : Layout) (ftz : Bool) : (ops L ftz).gep = (Concrete.ops L ftz).gep := by
  funext src fl b idx; exact gep_eq L src b idx

end AIRLean.Sem.FastGep
