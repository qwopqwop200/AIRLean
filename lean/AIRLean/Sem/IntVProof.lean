import AIRLean.Sem.Int

/-!
# The `Val` layer of the integer semantics, proved

`Sem/Int.lean` proves each `UInt64` operation equal to its `BitVec` specification
(`Sem/IntSpec.lean`). This file proves the evaluator's entry points of `Int.V` (operand decoding,
poison, lanes, intrinsic dispatch) equal to the same specification, so that an integer
instruction on `Val`s is covered end to end.

Model: an integer operand of width `w` (`0 < w ≤ 64`) is `ofW w A` for `A : IntW w`, that is
`.int w (u64 X)` or `.poison (.int w)`; `enc w` is the same on raw `UInt64` bits.

* **Operands.** `ints_enc`: `ints` of integer operands of one valid width is their bits, or
  `none` if one is poison. `ints_width`, `ints_undef`, `ints_bad`: two widths, `undef` and
  widths outside `1..64` are `unsupported`.
* **Instructions on scalars.** `binop_eq`: every integer `BinOp`, every flag, every
  poison/value combination equals `binSpec` (the specification's `lift2` for the operations
  that cannot fault, `liftDiv` for division and remainder); `binop_poison`,
  `binop_div_poison`, `binop_div_dividend` spell out the poison cases. `icmpV_eq`,
  `select_ofW`, `select_eq`, `cast_trunc`, `cast_zext`, `cast_sext`, `freeze_eq` likewise.
* **Lanes.** `lift_vec`: on operands with a vector of length `n` (scalars replicated), `lift f`
  is the vector of `f` on each lane, in order, faulting with the first faulting lane;
  `lift_ok`, `lift_lane`, `lift_mismatch` (vectors of different lengths are `unsupported`).
  `binop_vec`, `icmpV_vec`, `cast_vec`, `freeze_vec`, `select_vec`, `pure1_vec`: lane `i` of
  the result is the scalar instruction on lane `i`, so the scalar theorems apply lane-wise.
* **Intrinsics.** `intrinsic_llvm`, `intrinsic_air`: dispatch on the dot-separated name.
  `pure1_eq1`/`2`/`3`: an element-wise intrinsic on scalar operands is its `UInt64` function on
  the values' bits, poison if an operand is. One corollary per modelled `llvm.*` and `air.*`
  integer intrinsic (`llvm_smax`, ..., `air_insert_bits`) ties it to the specification.

Not proved (covered only by the differential test `tests/lean/test_lean_int.py`): that
`String.splitOn` splits a concrete name as expected (the kernel does not evaluate it); the
`unsupported` answers of invalid cast widths, `llvm.bswap` of a width not a multiple of 16,
`*.with.overflow`, `air.extract_bits` and `air.insert_bits` on vectors or out of range, and the
poison operands of `air.extract_bits`/`air.insert_bits`; `air.clz`/`air.ctz` with the
zero-is-undefined flag on a non-zero value (only `air_clz_zero` is stated). Calls with fewer
operands than the intrinsic takes read a default value through `args[i]!` (and panic in the
executable); well-formed IR never has them.
-/

namespace AIRLean.Sem.Int.V
open IntSpec
open PoisonOr (poison value)

/-! ## Generic lemmas on `List.mapM` and `forIn` -/

theorem list_mapM_isSome {α β : Type} {f : α → Option β} {l : List α}
    (h : ∀ a ∈ l, (f a).isSome) : (l.mapM f).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    obtain ⟨ls, h1⟩ := Option.isSome_iff_exists.mp (ih (fun x hx => h x (by simp [hx])))
    simp [List.mapM_cons, hb, h1]

theorem list_mapM_map {α β γ : Type} {f : α → Option β} {g : β → γ} {h : α → γ}
    (hfg : ∀ a b, f a = some b → g b = h a) {l : List α} {ls : List β}
    (e : l.mapM f = some ls) : ls.map g = l.map h := by
  induction l generalizing ls with
  | nil => simp at e; simp [← e]
  | cons a l ih =>
    rw [List.mapM_cons] at e
    cases ha : f a <;> cases hl : l.mapM f <;> simp [ha, hl] at e
    subst e
    simp [hfg _ _ ha, ih hl]

theorem list_mapM_none {α β : Type} {f : α → Option β} {l : List α} {a : α} (ha : a ∈ l)
    (h : f a = none) : l.mapM f = none := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp ha with e | e
    · subst e; simp [h]
    · cases hx : f x <;> simp [ih e]

theorem list_mapM_congr {α β : Type} {f g : α → R β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- A successful `mapM` gives each element's result, in order. -/
theorem list_mapM_get {α β : Type} [Inhabited β] {f : α → R β} {l : List α} {vs : List β}
    (e : l.mapM f = .ok vs) :
    vs.length = l.length ∧ ∀ i (hi : i < l.length), f l[i] = .ok vs[i]! := by
  induction l generalizing vs with
  | nil => cases e; simp
  | cons a l ih =>
    rw [List.mapM_cons] at e
    cases ha : f a with
    | error _ => rw [ha] at e; cases e
    | ok v =>
      cases hl : l.mapM f with
      | error _ => rw [ha, hl] at e; cases e
      | ok vs' =>
        rw [ha, hl] at e; cases e
        obtain ⟨h1, h2⟩ := ih hl
        refine ⟨by simp [h1], fun i hi => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using h2 i (by simpa using hi)

/-- The loop of `lift` and `select`: pushing the results of `g` over `l` is `mapM`. -/
theorem forIn_push (l : List Nat) (g : Nat → R Val) (acc : Array Val) :
    forIn l acc (fun i out => do let v ← g i; pure (ForInStep.yield (out.push v))) =
      (fun vs => acc ++ vs.toArray) <$> l.mapM g := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.forIn_cons, List.mapM_cons, bind_assoc, pure_bind, ih, map_bind]
    congr 1; funext v
    simp only [← bind_pure_comp]
    congr 1; funext vs
    simp

theorem forIn_range (n : Nat) (g : Nat → R Val) :
    forIn [:n] #[] (fun i out => do let v ← g i; pure (ForInStep.yield (out.push v))) =
      (fun vs => vs.toArray) <$> (List.range n).mapM g := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range', forIn_push]
  simp

/-- `forIn` over `l.map φ` whose body steps by `step` from states satisfying `I`. -/
theorem forIn_map_step {α γ β : Type} (φ : γ → α) (l : List γ)
    (body : α → β → R (ForInStep β)) (step : β → γ → β) (I : β → Prop)
    (hI : ∀ o s, I s → I (step s o))
    (hb : ∀ o s, I s → body (φ o) s = .ok (.yield (step s o)))
    (s : β) (hs : I s) : forIn (l.map φ) s body = .ok (l.foldl step s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.forIn_cons, hb a s hs]
    exact ih _ (hI a s hs)

@[simp] theorem get1_0 {α : Type} [Inhabited α] (a : α) : (#[a])[0]! = a := rfl
@[simp] theorem get2_0 {α : Type} [Inhabited α] (a b : α) : (#[a, b])[0]! = a := rfl
@[simp] theorem get2_1 {α : Type} [Inhabited α] (a b : α) : (#[a, b])[1]! = b := rfl
@[simp] theorem get3_0 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c])[0]! = a := rfl
@[simp] theorem get3_1 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c])[1]! = b := rfl
@[simp] theorem get3_2 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c])[2]! = c := rfl

theorem okW_of {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) : okW w = true := by simp [okW, h0, hw]

/-! ## Operands -/

/-- An integer operand of width `w`: its bits, or poison (`none`). -/
def enc (w : Nat) : Option UInt64 → Val
  | some x => .int w x
  | none => .poison (.int w)

theorem ofW_eq_enc {w : Nat} (A : IntW w) : ofW w A = enc w (A.toOption.map u64) := by
  obtain ⟨_ | X⟩ := A <;> rfl

/-- The state of the loop of `ints` after an operand. -/
def intsStep (w : Nat) (s : Option Nat × Array UInt64 × Bool) (o : Option UInt64) :
    Option Nat × Array UInt64 × Bool :=
  (some w, (match o with | some x => s.2.1.push x | none => s.2.1), s.2.2 || o.isNone)

theorem foldl_intsStep (w : Nat) (os : List (Option UInt64))
    (s : Option Nat × Array UInt64 × Bool) :
    os.foldl (intsStep w) s =
      (if os = [] then s.1 else some w, s.2.1 ++ (os.filterMap id).toArray,
        s.2.2 || os.any (·.isNone)) := by
  induction os generalizing s with
  | nil => simp
  | cons o os ih =>
    rw [List.foldl_cons, ih]
    cases o <;> simp [intsStep]

theorem mapM_id_eq (os : List (Option UInt64)) :
    os.mapM id = if os.any (·.isNone) then none else some (os.filterMap id) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [List.mapM_cons, ih]
    cases o <;> cases h : os.any (·.isNone) <;> simp [h]

/-- `ints` of integer operands of one valid width: their bits, or `none` if one is poison. -/
theorem ints_enc {w : Nat} (hw : okW w = true) (os : List (Option UInt64)) (hne : os ≠ []) :
    ints (os.map (enc w)).toArray = .ok ((os.mapM id).map fun xs => (w, xs.toArray)) := by
  unfold ints
  simp only [List.forIn_toArray]
  rw [forIn_map_step (enc w) os _ (intsStep w) (fun s => ∀ v, s.1 = some v → v = w)
    (fun o s _ v hv => by simp [intsStep] at hv; exact hv.symm)
    (fun o s hs => by
      cases h : s.1 with
      | none => cases o <;> simp [enc, hw, intsStep] <;> rfl
      | some v => cases hs v h; cases o <;> simp [enc, hw, intsStep] <;> rfl)
    _ (by simp)]
  rw [foldl_intsStep, mapM_id_eq]
  cases h : os.any (·.isNone) <;> simp [hne] <;> rfl

theorem ints_ofW1 {w : Nat} (hw : okW w = true) (A : IntW w) :
    ints #[ofW w A] = .ok (A.toOption.map fun X => (w, #[u64 X])) := by
  have e : #[ofW w A] = ([A.toOption.map u64].map (enc w)).toArray := by simp [ofW_eq_enc]
  rw [e, ints_enc hw _ (by simp)]
  obtain ⟨_ | X⟩ := A <;> rfl

theorem ints_ofW2 {w : Nat} (hw : okW w = true) (A B : IntW w) :
    ints #[ofW w A, ofW w B] =
      .ok (do let X ← A.toOption; let Y ← B.toOption; pure (w, #[u64 X, u64 Y])) := by
  have e : #[ofW w A, ofW w B] =
      ([A.toOption.map u64, B.toOption.map u64].map (enc w)).toArray := by simp [ofW_eq_enc]
  rw [e, ints_enc hw _ (by simp)]
  obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B <;> rfl

theorem ints_ofW3 {w : Nat} (hw : okW w = true) (A B C : IntW w) :
    ints #[ofW w A, ofW w B, ofW w C] =
      .ok (do let X ← A.toOption; let Y ← B.toOption; let Z ← C.toOption
              pure (w, #[u64 X, u64 Y, u64 Z])) := by
  have e : #[ofW w A, ofW w B, ofW w C] =
      ([A.toOption.map u64, B.toOption.map u64, C.toOption.map u64].map (enc w)).toArray := by
    simp [ofW_eq_enc]
  rw [e, ints_enc hw _ (by simp)]
  obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B <;> obtain ⟨_ | Z⟩ := C <;> rfl

/-! ## Lanes -/

/-- `v` is not a vector operand: `lift` passes it unchanged. -/
def Scalar (v : Val) : Prop := vecLen #[v] = none

theorem scalar_ofW {w : Nat} (A : IntW w) : Scalar (ofW w A) := by
  obtain ⟨_ | X⟩ := A <;> rfl

theorem scalar_int (w : Nat) (x : UInt64) : Scalar (.int w x) := rfl

theorem vecLen_none {args : Array Val} (h : ∀ a ∈ args, Scalar a) : vecLen args = none := by
  unfold vecLen
  rw [Array.findSome?_eq_none_iff]
  intro a ha
  have := h a ha
  unfold Scalar vecLen at this
  simpa using this

theorem lift_scalar {f : Array Val → R Val} {args : Array Val} (h : vecLen args = none) :
    lift f args = f args := by
  unfold lift; rw [h]

/-- Lane `i` of an operand: the element of a vector, the operand itself for a scalar. -/
def laneAt (i : Nat) : Val → Val
  | .vec xs => xs[i]!
  | .poison (.vec _ t) => .poison t
  | v => v

theorem lanes_get {n : Nat} {a : Val} {l : Array Val} (h : lanes n a = some l) {i : Nat}
    (hi : i < n) : l[i]! = laneAt i a := by
  unfold lanes at h
  split at h
  · split at h <;> simp_all [laneAt]
  · split at h
    · cases h; rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_replicate]; rfl
    · cases h
  · cases h; rename_i v h1 h2
    rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_replicate]
    unfold laneAt; split <;> simp_all

/-- On vector operands of length `n` (scalars replicated), `lift f` is the vector of `f` on
each lane, in lane order; the first faulting lane gives the fault. -/
theorem lift_vec {f : Array Val → R Val} {args : Array Val} {n : Nat}
    (h : vecLen args = some n) (hl : ∀ a ∈ args, (lanes n a).isSome) :
    lift f args = (fun vs => Val.vec vs.toArray) <$>
      (List.range n).mapM (fun i => f (args.map (laneAt i))) := by
  have hs : (args.mapM (lanes n)).isSome := by
    rw [Array.mapM_eq_mapM_toList]
    have := list_mapM_isSome (f := lanes n) (l := args.toList)
      (fun a ha => hl a (by simpa using ha))
    revert this; cases args.toList.mapM (lanes n) <;> simp
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp hs
  have hmap : ∀ i < n, ls.map (fun l => l[i]!) = args.map (laneAt i) := by
    intro i hi
    rw [Array.mapM_eq_mapM_toList] at hls
    cases e : args.toList.mapM (lanes n) <;> rw [e] at hls <;> simp at hls
    subst hls
    apply Array.toList_inj.mp
    simpa using list_mapM_map (fun a b hab => lanes_get hab hi) e
  unfold lift
  rw [h]; simp only [hls]
  rw [forIn_range, list_mapM_congr (fun i hi => by rw [hmap i (List.mem_range.mp hi)])]
  simp [bind_pure_comp]

/-- A vector result: lane `i` is `f` on lane `i` of the operands. -/
theorem lift_lane {f : Array Val → R Val} {args : Array Val} {n : Nat} {out : Array Val}
    (h : vecLen args = some n) (hl : ∀ a ∈ args, (lanes n a).isSome)
    (e : lift f args = .ok (.vec out)) :
    out.size = n ∧ ∀ i < n, f (args.map (laneAt i)) = .ok out[i]! := by
  rw [lift_vec h hl] at e
  cases hm : (List.range n).mapM (fun i => f (args.map (laneAt i))) with
  | error _ => rw [hm] at e; cases e
  | ok vs =>
    rw [hm] at e; cases e
    obtain ⟨h1, h2⟩ := list_mapM_get hm
    refine ⟨by simp [h1], fun i hi => ?_⟩
    have := h2 i (by simpa using hi)
    simp only [List.getElem_range] at this
    rw [this]; simp

/-- Vector operands of different lengths are not decided. -/
theorem lift_mismatch {f : Array Val → R Val} {args : Array Val} {n : Nat} {a : Val}
    (h : vecLen args = some n) (ha : a ∈ args) (hn : lanes n a = none) :
    lift f args = unsupported "vector operands of different lengths" := by
  have : args.mapM (lanes n) = none := by
    rw [Array.mapM_eq_mapM_toList, list_mapM_none (by simpa using ha) hn]; rfl
  unfold lift; rw [h]; simp only [this]

theorem vecLen_ofW1 {w : Nat} (A : IntW w) : vecLen #[ofW w A] = none :=
  vecLen_none (by simp [scalar_ofW])

theorem vecLen_ofW2 {w : Nat} (A B : IntW w) : vecLen #[ofW w A, ofW w B] = none :=
  vecLen_none (by simp [scalar_ofW])

theorem vecLen_ofW3 {w : Nat} (A B C : IntW w) : vecLen #[ofW w A, ofW w B, ofW w C] = none :=
  vecLen_none (by simp [scalar_ofW])

/-! ## Instructions on scalars -/

/-- The specification of an integer `BinOp` on poison-or-value operands: `lift2` for the
operations that cannot fault, `liftDiv` for division and remainder. -/
def binSpec {w : Nat} (op : IR.BinOp) (f : IntFlags) (A B : IntW w) : Except Fault (IntW w) :=
  match op with
  | .add => pure (lift2 (IntSpec.add f) A B)
  | .sub => pure (lift2 (IntSpec.sub f) A B)
  | .mul => pure (lift2 (IntSpec.mul f) A B)
  | .and => pure (lift2 IntSpec.and A B)
  | .or => pure (lift2 IntSpec.or A B)
  | .xor => pure (lift2 IntSpec.xor A B)
  | .shl => pure (lift2 (IntSpec.shl f) A B)
  | .lshr => pure (lift2 (IntSpec.lshr f) A B)
  | .ashr => pure (lift2 (IntSpec.ashr f) A B)
  | .udiv => liftDiv (IntSpec.udiv f) A B
  | .urem => liftDiv IntSpec.urem A B
  | .sdiv => liftDiv (IntSpec.sdiv f) A B
  | .srem => liftDiv IntSpec.srem A B
  | _ => throw (.unsupported "float operation on integers")

/-- The float `BinOp`s. -/
def isFloat : IR.BinOp → Bool
  | .fadd | .fsub | .fmul | .fdiv | .frem => true
  | _ => false

theorem liftDiv_val {w : Nat} {g : BitVec w → BitVec w → Except Fault (IntW w)}
    (hg : ∀ X, g X 0 = throw .divByZero) (X Y : BitVec w) :
    liftDiv g (.value X) (.value Y) = g X Y := by
  change (if Y = 0 then throw .divByZero else g X Y) = g X Y
  by_cases h : Y = 0
  · subst h; rw [ite_eq_left rfl, hg]
  · rw [ite_eq_right h]

theorem liftDiv_poison {w : Nat} {g : BitVec w → BitVec w → Except Fault (IntW w)}
    {Y : BitVec w} (hY : Y ≠ 0) : liftDiv g .poison (.value Y) = pure .poison := by
  change (if Y = 0 then throw Fault.divByZero else pure (PoisonOr.poison : IntW w)) = _
  rw [ite_eq_right hY]

/-- `binS` on the bits of two values is the specification (every `BinOp`, every flag). -/
theorem binS_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (op : IR.BinOp) (f : IntFlags)
    (X Y : BitVec w) :
    binS op f w (u64 X) (u64 Y) = (binSpec op f (.value X) (.value Y)).map (ofW w) := by
  cases op <;> simp only [binS, binSpec]
  · exact add_eq h0 hw f X Y
  · exact sub_eq h0 hw f X Y
  · exact mul_eq h0 hw f X Y
  · rw [liftDiv_val (fun X => by simp [IntSpec.sdiv]) X Y]; exact sdiv_eq h0 hw f X Y
  · rw [liftDiv_val (fun X => by simp [IntSpec.udiv]) X Y]; exact udiv_eq hw f X Y
  · rw [liftDiv_val (fun X => by simp [IntSpec.srem]) X Y]; exact srem_eq h0 hw X Y
  · rw [liftDiv_val (fun X => by simp [IntSpec.urem]) X Y]; exact urem_eq hw X Y
  · exact shl_eq h0 hw f X Y
  · exact lshr_eq hw f X Y
  · exact ashr_eq h0 hw f X Y
  · exact and_eq hw X Y
  · exact or_eq hw X Y
  · exact xor_eq hw X Y
  all_goals rfl

theorem u64_eq_zero {w : Nat} (hw : w ≤ 64) (Y : BitVec w) : u64 Y = 0 ↔ Y = 0 :=
  (rel_u64 hw Y).eq_iff rel_zero

/-- An integer instruction on scalar operands, poison or not, is the specification: every
integer `BinOp`, every flag, every width `1..64`. -/
theorem binop_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (op : IR.BinOp) (hop : isFloat op = false)
    (f : IntFlags) (A B : IntW w) :
    binop op f (ofW w A) (ofW w B) = (binSpec op f A B).map (ofW w) := by
  unfold binop
  rw [lift_scalar (vecLen_ofW2 A B)]
  simp only [get2_0, get2_1, ints_ofW2 (okW_of h0 hw)]
  obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B
  · cases op <;> simp [isFloat] at hop <;> exact rfl
  · by_cases hY : Y = 0
    · subst hY; cases op <;> simp [isFloat] at hop <;> exact rfl
    · have : u64 Y ≠ 0 := fun e => hY ((u64_eq_zero hw Y).mp e)
      cases op <;> simp [isFloat] at hop <;> simp [ofW, width, isDiv, binSpec, this] <;>
        first | exact rfl | (erw [liftDiv_poison hY]; exact rfl)
  · cases op <;> simp [isFloat] at hop <;> exact rfl
  · exact binS_eq h0 hw op f X Y

/-! Poison, as LangRef 14 (`binSpec` is `lift2`/`liftDiv`). -/

/-- Division and remainder by poison is undefined behaviour (LangRef: the divisor may be 0). -/
theorem binop_div_poison {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (op : IR.BinOp)
    (hd : isDiv op = true) (f : IntFlags) (A : IntW w) :
    binop op f (ofW w A) (.poison (.int w)) = .error (.poisonUse "divisor") := by
  rw [show Val.poison (.int w) = ofW w .poison from rfl,
    binop_eq h0 hw op (by cases op <;> simp_all [isDiv, isFloat]) f]
  cases op <;> simp [isDiv] at hd <;> exact rfl

/-- A poison dividend: division by zero is undefined behaviour, by anything else poison. -/
theorem binop_div_dividend {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (op : IR.BinOp)
    (hd : isDiv op = true) (f : IntFlags) (Y : BitVec w) :
    binop op f (.poison (.int w)) (.int w (u64 Y)) =
      if Y = 0 then .error .divByZero else .ok (.poison (.int w)) := by
  rw [show Val.poison (.int w) = ofW w .poison from rfl,
    show Val.int w (u64 Y) = ofW w (.value Y) from rfl,
    binop_eq h0 hw op (by cases op <;> simp_all [isDiv, isFloat]) f]
  by_cases hY : Y = 0
  · subst hY; cases op <;> simp [isDiv] at hd <;> exact rfl
  · rw [ite_eq_right hY]
    cases op <;> simp [isDiv] at hd <;> simp only [binSpec] <;> erw [liftDiv_poison hY] <;> rfl

/-- `icmp` on poison-or-value operands: poison if either is. -/
def icmpSpec {w : Nat} (p : IR.ICmp) (A B : IntW w) : IntW 1 := do
  let X ← A
  let Y ← B
  pure (BitVec.ofBool (IntSpec.icmp p X Y))

theorem ofBool_eq (b : Bool) : ofBool b = ofW 1 (.value (BitVec.ofBool b)) := by
  cases b <;> rfl

theorem icmpV_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (p : IR.ICmp) (A B : IntW w) :
    icmpV p (ofW w A) (ofW w B) = .ok (ofW 1 (icmpSpec p A B)) := by
  unfold icmpV
  rw [lift_scalar (vecLen_ofW2 A B), ints_ofW2 (okW_of h0 hw)]
  obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B
  · exact rfl
  · exact rfl
  · exact rfl
  · show Except.ok (ofBool (icmp p w (u64 X) (u64 Y))) = _
    rw [icmp_eq h0 hw, ofBool_eq]; rfl

/-- A scalar condition: `select` does not look at `ty` except as the type of a poison result. -/
theorem select_scalar (ty : IR.Ty) {c : Val} (hc : Scalar c) (a b : Val) :
    select ty c a b = match (generalizing := false) c with
      | .int 1 x => pure (if x != 0 then a else b)
      | .poison _ => pure (.poison ty)
      | .undef _ => unsupported "undef select condition"
      | _ => unsupported "select condition" := by
  unfold select
  split
  · exact absurd hc (by simp [Scalar, vecLen])
  · exact absurd hc (by simp [Scalar, vecLen])
  · rfl

theorem u64_ne_zero1 (c : BitVec 1) : (u64 c != 0) = decide (c = 1#1) := by
  rw [(rel_u64 (by omega) c).bne rel_zero]
  revert c; decide

/-- `select` with a scalar `i1` condition, poison or not, arms of any type. -/
theorem select_ofW (ty : IR.Ty) (C : IntW 1) (a b : Val) :
    select ty (ofW 1 C) a b = .ok (match C.toOption with
      | none => .poison ty
      | some c => if c = 1#1 then a else b) := by
  rw [select_scalar ty (scalar_ofW C)]
  obtain ⟨_ | c⟩ := C
  · rfl
  · show Except.ok (if u64 c != 0 then a else b) = _
    rw [u64_ne_zero1]; simp

/-- `select` of integers is `IntSpec.select`. -/
theorem select_eq {w : Nat} (C : IntW 1) (A B : IntW w) :
    select (.int w) (ofW 1 C) (ofW w A) (ofW w B) = .ok (ofW w (IntSpec.select C A B)) := by
  rw [select_ofW]
  obtain ⟨_ | c⟩ := C
  · rfl
  · show Except.ok (if c = 1#1 then ofW w A else ofW w B) =
      .ok (ofW w (if c = 1#1 then A else B))
    split <;> rfl

theorem cast_ofW {w v : Nat} (op : IR.CastOp) (A : IntW w) :
    cast op v (ofW w A) = (do
      if !(okW w && okW v) then unsupported s!"i{w} to i{v}"
      let valid := match op with
        | .trunc => v < w
        | .zext | .sext => w < v
        | _ => false
      if !valid then unsupported "cast widths"
      match ← ints #[ofW w A] with
      | none => pure (.poison (.int v))
      | some (w, xs) =>
        pure (.int v (match op with
          | .trunc => trunc v xs[0]!
          | .sext => sext w v xs[0]!
          | _ => xs[0]!))) := by
  unfold cast
  rw [lift_scalar (vecLen_ofW1 A)]
  obtain ⟨_ | X⟩ := A <;> rfl

private theorem cast_eq_of_rel {w v : Nat} (op : IR.CastOp) (hw0 : 0 < w) (hw : w ≤ 64)
    (hv0 : 0 < v) (hv : v ≤ 64)
    (hvalid : (match op with | .trunc => v < w | .zext | .sext => w < v | _ => false) = true)
    (G : BitVec w → BitVec v)
    (hrel : ∀ X, Rel v (match op with | .trunc => trunc v (u64 X) | .sext => sext w v (u64 X) | _ => u64 X) (G X))
    (A : IntW w) : cast op v (ofW w A) = .ok (ofW v (A >>= fun X => .value (G X))) := by
  rw [cast_ofW]
  simp only [okW_of hw0 hw, okW_of hv0 hv, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hvalid, ints_ofW1 (okW_of hw0 hw)]
  obtain ⟨_ | X⟩ := A
  · rfl
  · simp only [Option.map_some, pure, Except.pure]
    show Except.ok (Val.int v _) = .ok (.int v (u64 (G X)))
    simp only [get1_0]; rw [(hrel X).eq_u64]

theorem cast_trunc {w v : Nat} (hv0 : 0 < v) (hvw : v < w) (hw : w ≤ 64) (A : IntW w) :
    cast .trunc v (ofW w A) = .ok (ofW v (A >>= fun X => .value (IntSpec.resize v X))) :=
  cast_eq_of_rel .trunc (by omega) hw hv0 (by omega) (by simpa using hvw) _
    (fun X => rel_trunc (by omega) (rel_u64 hw X)) A

theorem cast_zext {w v : Nat} (hw0 : 0 < w) (hwv : w < v) (hv : v ≤ 64) (A : IntW w) :
    cast .zext v (ofW w A) = .ok (ofW v (A >>= fun X => .value (IntSpec.resize v X))) :=
  cast_eq_of_rel .zext hw0 (by omega) (by omega) hv (by simpa using hwv) _
    (fun X => rel_zext (Nat.le_of_lt hwv) (rel_u64 (by omega) X)) A

theorem cast_sext {w v : Nat} (hw0 : 0 < w) (hwv : w < v) (hv : v ≤ 64) (A : IntW w) :
    cast .sext v (ofW w A) = .ok (ofW v (A >>= fun X => .value (IntSpec.sext v X))) :=
  cast_eq_of_rel .sext hw0 (by omega) (by omega) hv (by simpa using hwv) _
    (fun X => rel_sext hw0 (Nat.le_of_lt hwv) hv (rel_u64 (by omega) X)) A

/-- `freeze` of poison is the caller's value `c`, cut to `w` bits. -/
theorem freeze_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (c : UInt64) (A : IntW w) :
    freeze c (ofW w A) = .ok (ofW w (.value (IntSpec.freeze (BitVec.ofNat w c.toNat) A))) := by
  unfold freeze
  rw [lift_scalar (vecLen_ofW1 A)]
  obtain ⟨_ | X⟩ := A
  · show (if okW w then pure (Val.int w (c &&& mask w)) else unsupported s!"i{w}") = _
    rw [okW_of h0 hw, ite_eq_left rfl]
    show Except.ok _ = Except.ok (Val.int w (u64 (BitVec.ofNat w c.toNat)))
    have h : Rel w (c &&& mask w) (BitVec.ofNat w c.toNat) := by
      rw [Rel, toNat_and_mask hw, BitVec.toNat_ofNat]
    rw [h.eq_u64]
  · rfl

/-! ## Instructions on vectors -/

/-- When the lanes are scalars, lane `i` of `lift g` is `lift g` (that is, `g`) on lane `i`. -/
theorem lift_vec_lanes {g : Array Val → R Val} {args : Array Val} {n : Nat}
    (h : vecLen args = some n) (hl : ∀ a ∈ args, (lanes n a).isSome)
    (hs : ∀ i < n, ∀ a ∈ args, Scalar (laneAt i a)) :
    lift g args = (fun vs => Val.vec vs.toArray) <$>
      (List.range n).mapM (fun i => lift g (args.map (laneAt i))) := by
  rw [lift_vec h hl]
  congr 1
  apply list_mapM_congr
  intro i hi
  rw [lift_scalar (vecLen_none (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hx
    exact hs i (List.mem_range.mp hi) a ha))]

/-- `lift` of a two-operand function: lane `i` is the scalar function on lane `i`. -/
theorem lift_vec2 {g : Array Val → R Val} {a b : Val} {n : Nat} (h : vecLen #[a, b] = some n)
    (ha : (lanes n a).isSome) (hb : (lanes n b).isSome)
    (hs : ∀ i < n, Scalar (laneAt i a) ∧ Scalar (laneAt i b)) :
    lift g #[a, b] = (fun vs => Val.vec vs.toArray) <$>
      (List.range n).mapM (fun i => lift g #[laneAt i a, laneAt i b]) := by
  simpa using lift_vec_lanes h (by simp [ha, hb])
    (fun i hi x hx => by simp at hx; rcases hx with rfl | rfl; exact (hs i hi).1; exact (hs i hi).2)

theorem binop_vec {op : IR.BinOp} {f : IntFlags} {a b : Val} {n : Nat}
    (h : vecLen #[a, b] = some n) (ha : (lanes n a).isSome) (hb : (lanes n b).isSome)
    (hs : ∀ i < n, Scalar (laneAt i a) ∧ Scalar (laneAt i b)) :
    binop op f a b = (fun vs => Val.vec vs.toArray) <$>
      (List.range n).mapM (fun i => binop op f (laneAt i a) (laneAt i b)) :=
  lift_vec2 h ha hb hs

/-- `select` with a vector condition: lane `i` is the scalar `select` of lane `i`. -/
theorem select_vec {n : Nat} {t : IR.Ty} {c a b : Val} (hc : ¬ Scalar c)
    (hcl : (lanes n c).isSome) (ha : (lanes n a).isSome) (hb : (lanes n b).isSome)
    (hs : ∀ i < n, Scalar (laneAt i c)) :
    select (.vec n t) c a b = (fun vs => Val.vec vs.toArray) <$>
      (List.range n).mapM (fun i => select t (laneAt i c) (laneAt i a) (laneAt i b)) := by
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hcl
  obtain ⟨as, has⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hb
  have body : ∀ i ∈ List.range n,
      (match cs[i]! with
        | .int 1 x => pure (if x != 0 then as[i]! else bs[i]!)
        | .poison _ => pure (.poison t)
        | .undef _ => unsupported "undef select condition"
        | _ => unsupported "select condition" : R Val) =
      select t (laneAt i c) (laneAt i a) (laneAt i b) := by
    intro i hi
    have hi := List.mem_range.mp hi
    rw [select_scalar t (hs i hi), lanes_get hcs hi, lanes_get has hi, lanes_get hbs hi]
  rcases c with _ | _ | _ | _ | ty' | _ | xs | _
  case vec =>
    rw [← list_mapM_congr body]
    unfold select; simp only [hcs, has, hbs]
    rw [forIn_range, map_eq_pure_bind, bind_assoc]
    simp only [pure_bind]; rfl
  case poison =>
    cases ty'
    case vec m t' =>
      rw [← list_mapM_congr body]
      unfold select; simp only [hcs, has, hbs]
      rw [forIn_range, map_eq_pure_bind, bind_assoc]
      simp only [pure_bind]; rfl
    all_goals exact absurd rfl hc
  all_goals exact absurd rfl hc

/-! ## Intrinsics

`intrinsic_llvm`, `intrinsic_air`: dispatch by the dot-separated name (`llvm.smax.i32`,
`air.max.s.v4i32`; the `.s.` component gives the signedness). `pure1_eq1`/`2`/`3`: an
element-wise intrinsic on scalar operands is its function on the bits of the values, poison
if an operand is. Then one corollary per modelled intrinsic, on scalar operands
`ofW w A`, ... (`0 < w ≤ 64`), against the specification in `Sem/IntSpec.lean`. -/

theorem intrinsic_llvm {name base : String} {rest : List String} (args : Array Val)
    (h : name.splitOn "." = "llvm" :: base :: rest) :
    intrinsic name args = llvmIntr base rest args := by
  simp [intrinsic, h]

theorem intrinsic_air {name fam : String} {rest : List String} (args : Array Val)
    (h : name.splitOn "." = "air" :: fam :: rest) :
    intrinsic name args = airIntr fam (rest.dropLast.contains "s") args := by
  simp [intrinsic, h]

theorem pure1_eq1 {w : Nat} (hw : okW w = true) {g : Nat → Array UInt64 → R Val}
    {G : BitVec w → IntW w} (hg : ∀ X, g w #[u64 X] = .ok (ofW w (G X))) (A : IntW w) :
    pure1 g #[ofW w A] = .ok (ofW w (A >>= G)) := by
  unfold pure1
  rw [lift_scalar (vecLen_ofW1 A), ints_ofW1 hw]
  obtain ⟨_ | X⟩ := A
  · rfl
  · exact hg X

theorem pure1_eq2 {w : Nat} (hw : okW w = true) {g : Nat → Array UInt64 → R Val}
    {G : BitVec w → BitVec w → IntW w} (hg : ∀ X Y, g w #[u64 X, u64 Y] = .ok (ofW w (G X Y)))
    (A B : IntW w) : pure1 g #[ofW w A, ofW w B] = .ok (ofW w (lift2 G A B)) := by
  unfold pure1
  rw [lift_scalar (vecLen_ofW2 A B), ints_ofW2 hw]
  obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B
  any_goals rfl
  exact hg X Y

theorem pure1_eq3 {w : Nat} (hw : okW w = true) {g : Nat → Array UInt64 → R Val}
    {G : BitVec w → BitVec w → BitVec w → IntW w}
    (hg : ∀ X Y Z, g w #[u64 X, u64 Y, u64 Z] = .ok (ofW w (G X Y Z))) (A B C : IntW w) :
    pure1 g #[ofW w A, ofW w B, ofW w C] =
      .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; G X Y Z)) := by
  unfold pure1
  rw [lift_scalar (vecLen_ofW3 A B C), ints_ofW3 hw]
  obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B <;> obtain ⟨_ | Z⟩ := C
  any_goals rfl
  exact hg X Y Z

theorem ok1_rel {w : Nat} {r : UInt64} {X : BitVec w} (h : Rel w r X) :
    ok1 w r = .ok (ofW w (.value X)) := by
  rw [h.eq_u64]; rfl

theorem extract2 {α : Type} (a b : α) : (#[a, b]).extract 0 2 = #[a, b] :=
  Array.extract_eq_self_of_le (by simp)

theorem extract3 {α : Type} (a b c : α) : (#[a, b, c]).extract 0 3 = #[a, b, c] :=
  Array.extract_eq_self_of_le (by simp)

private theorem pure1_rel1 {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {g : Nat → UInt64 → UInt64}
    {G : BitVec w → BitVec w} (hr : ∀ {x X}, Rel w x X → Rel w (g w x) (G X)) (A : IntW w) :
    pure1 (fun w xs => ok1 w (g w xs[0]!)) #[ofW w A] = .ok (ofW w (A >>= fun X => .value (G X))) :=
  pure1_eq1 (okW_of h0 hw) (fun X => ok1_rel (hr (rel_u64 hw X))) A

private theorem pure1_rel2 {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {g : Nat → UInt64 → UInt64 → UInt64}
    {G : BitVec w → BitVec w → BitVec w}
    (hr : ∀ {x y X Y}, Rel w x X → Rel w y Y → Rel w (g w x y) (G X Y)) (A B : IntW w) :
    pure1 (fun w xs => ok1 w (g w xs[0]! xs[1]!)) #[ofW w A, ofW w B] =
      .ok (ofW w (lift2 (fun X Y => .value (G X Y)) A B)) :=
  pure1_eq2 (okW_of h0 hw) (fun X Y => ok1_rel (hr (rel_u64 hw X) (rel_u64 hw Y))) A B

private theorem pure1_rel3 {w : Nat} (h0 : 0 < w) (hw : w ≤ 64)
    {g : Nat → UInt64 → UInt64 → UInt64 → UInt64} {G : BitVec w → BitVec w → BitVec w → BitVec w}
    (hr : ∀ {x y z X Y Z}, Rel w x X → Rel w y Y → Rel w z Z → Rel w (g w x y z) (G X Y Z))
    (A B C : IntW w) :
    pure1 (fun w xs => ok1 w (g w xs[0]! xs[1]! xs[2]!)) #[ofW w A, ofW w B, ofW w C] =
      .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; .value (G X Y Z))) :=
  pure1_eq3 (okW_of h0 hw) (fun X Y Z => ok1_rel (hr (rel_u64 hw X) (rel_u64 hw Y) (rel_u64 hw Z))) A B C

section LLVM
variable {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (rest : List String)
include h0 hw

theorem llvm_smax (A B : IntW w) : llvmIntr "smax" rest #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.smax X Y)) A B)) := by
  simp only [llvmIntr, extract2]; exact pure1_rel2 h0 hw (rel_smax h0 hw) A B

theorem llvm_smin (A B : IntW w) : llvmIntr "smin" rest #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.smin X Y)) A B)) := by
  simp only [llvmIntr, extract2]; exact pure1_rel2 h0 hw (rel_smin h0 hw) A B

theorem llvm_umax (A B : IntW w) : llvmIntr "umax" rest #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.umax X Y)) A B)) := by
  simp only [llvmIntr, extract2]; exact pure1_rel2 h0 hw (g := fun _ => umax) rel_umax A B

theorem llvm_umin (A B : IntW w) : llvmIntr "umin" rest #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.umin X Y)) A B)) := by
  simp only [llvmIntr, extract2]; exact pure1_rel2 h0 hw (g := fun _ => umin) rel_umin A B

theorem llvm_abs (p : Bool) (A : IntW w) :
    llvmIntr "abs" rest #[ofW w A, ofBool p] = .ok (ofW w (A >>= IntSpec.abs p)) := by
  simp only [llvmIntr, ofBool]
  exact pure1_eq1 (okW_of h0 hw) (fun X => by cases p <;> exact abs_eq h0 hw _ X) A

theorem llvm_fshl (A B C : IntW w) : llvmIntr "fshl" rest #[ofW w A, ofW w B, ofW w C] =
    .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; .value (IntSpec.fshl X Y Z))) := by
  simp only [llvmIntr, extract3]; exact pure1_rel3 h0 hw (rel_fshl h0 hw) A B C

theorem llvm_fshr (A B C : IntW w) : llvmIntr "fshr" rest #[ofW w A, ofW w B, ofW w C] =
    .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; .value (IntSpec.fshr X Y Z))) := by
  simp only [llvmIntr, extract3]; exact pure1_rel3 h0 hw (rel_fshr h0 hw) A B C

theorem llvm_sadd_sat (r : List String) (A B : IntW w) :
    llvmIntr "sadd" ("sat" :: r) #[ofW w A, ofW w B] =
      .ok (ofW w (lift2 (fun X Y => .value (IntSpec.addSat true X Y)) A B)) := by
  simp only [llvmIntr, extract2]; exact pure1_rel2 h0 hw (rel_addSat h0 hw true) A B

theorem llvm_uadd_sat (r : List String) (A B : IntW w) :
    llvmIntr "uadd" ("sat" :: r) #[ofW w A, ofW w B] =
      .ok (ofW w (lift2 (fun X Y => .value (IntSpec.addSat false X Y)) A B)) := by
  simp only [llvmIntr, extract2]; exact pure1_rel2 h0 hw (rel_addSat h0 hw false) A B

theorem llvm_ssub_sat (r : List String) (A B : IntW w) :
    llvmIntr "ssub" ("sat" :: r) #[ofW w A, ofW w B] =
      .ok (ofW w (lift2 (fun X Y => .value (IntSpec.subSat true X Y)) A B)) := by
  simp only [llvmIntr, extract2]; exact pure1_rel2 h0 hw (rel_subSat h0 hw true) A B

theorem llvm_usub_sat (r : List String) (A B : IntW w) :
    llvmIntr "usub" ("sat" :: r) #[ofW w A, ofW w B] =
      .ok (ofW w (lift2 (fun X Y => .value (IntSpec.subSat false X Y)) A B)) := by
  simp only [llvmIntr, extract2]; exact pure1_rel2 h0 hw (rel_subSat h0 hw false) A B

end LLVM

theorem llvm_expect (rest : List String) (args : Array Val) (h : 0 < args.size) :
    llvmIntr "expect" rest args = .ok args[0] := by
  simp only [llvmIntr, Array.getElem?_eq_getElem h]; rfl

/-- `llvm.*.with.overflow` on scalars: the pair of the specification, or a pair of poisons. -/
def ovfSpec {w : Nat} (o : BitVec w → BitVec w → BitVec w × Bool) (A B : IntW w) : Val :=
  match A.toOption, B.toOption with
  | some X, some Y => ofPair w (o X Y)
  | _, _ => .agg #[.poison (.int w), .poison (.int 1)]

section Overflow
variable {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (r : List String)
include h0 hw

private theorem withOverflow_eq (b : String) {o : BitVec w → BitVec w → BitVec w × Bool}
    (hb : (b == "sadd" || b == "uadd" || b == "ssub" || b == "usub" || b == "smul" || b == "umul") = true)
    (hg : ∀ X Y, (match b with
      | "sadd" => (pure (saddo w (u64 X) (u64 Y)) : R Val) | "uadd" => pure (uaddo w (u64 X) (u64 Y))
      | "ssub" => pure (ssubo w (u64 X) (u64 Y)) | "usub" => pure (usubo w (u64 X) (u64 Y))
      | "smul" => pure (smulo w (u64 X) (u64 Y)) | "umul" => pure (umulo w (u64 X) (u64 Y))
      | _ => unsupported s!"llvm.{b}.with.overflow") = .ok (ofPair w (o X Y)))
    {A B : IntW w}
    (hdisp : llvmIntr b ("with" :: "overflow" :: r) #[ofW w A, ofW w B] = withOverflow1 b #[ofW w A, ofW w B]) :
    llvmIntr b ("with" :: "overflow" :: r) #[ofW w A, ofW w B] = .ok (ovfSpec o A B) := by
  rw [hdisp]; unfold withOverflow1
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ints_ofW2 (okW_of h0 hw)]
  obtain ⟨_ | X⟩ := A <;> obtain ⟨_ | Y⟩ := B
  any_goals rfl
  exact hg X Y

theorem llvm_sadd_with_overflow (A B : IntW w) :
    llvmIntr "sadd" ("with" :: "overflow" :: r) #[ofW w A, ofW w B] =
      .ok (ovfSpec IntSpec.saddo A B) :=
  withOverflow_eq h0 hw r "sadd" rfl (fun X Y => congrArg Except.ok (saddo_eq h0 hw X Y))
    (by simp (config := { decide := true }) only [llvmIntr, withOverflow1, extract2, vecLen_ofW2])

end Overflow

section AIR
variable {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (s : Bool)
include h0 hw

theorem air_max (A B : IntW w) : airIntr "max" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.max s X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (rel_max h0 hw s) A B

theorem air_min (A B : IntW w) : airIntr "min" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.min s X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (rel_min h0 hw s) A B

theorem air_abs_diff (A B : IntW w) : airIntr "abs_diff" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.absDiff s X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (rel_absDiff h0 hw s) A B

theorem air_mul_hi (A B : IntW w) : airIntr "mul_hi" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.mulHi s X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (rel_mulHi h0 hw s) A B

theorem air_add_sat (A B : IntW w) : airIntr "add_sat" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.addSat s X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (rel_addSat h0 hw s) A B

theorem air_sub_sat (A B : IntW w) : airIntr "sub_sat" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.subSat s X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (rel_subSat h0 hw s) A B

theorem air_hadd (A B : IntW w) : airIntr "hadd" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.hadd s X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (rel_hadd h0 hw s) A B

theorem air_rhadd (A B : IntW w) : airIntr "rhadd" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.rhadd s X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (rel_rhadd h0 hw s) A B

theorem air_rotate (A B : IntW w) : airIntr "rotate" s #[ofW w A, ofW w B] =
    .ok (ofW w (lift2 (fun X Y => .value (IntSpec.rotate X Y)) A B)) := by
  simp only [airIntr, extract2]; exact pure1_rel2 h0 hw (g := fun w x y => fshl w x x y) (rel_rotate h0 hw) A B

theorem air_max3 (A B C : IntW w) : airIntr "max3" s #[ofW w A, ofW w B, ofW w C] =
    .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; .value (IntSpec.max3 s X Y Z))) := by
  simp only [airIntr, extract3]; exact pure1_rel3 h0 hw (rel_max3 h0 hw s) A B C

theorem air_min3 (A B C : IntW w) : airIntr "min3" s #[ofW w A, ofW w B, ofW w C] =
    .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; .value (IntSpec.min3 s X Y Z))) := by
  simp only [airIntr, extract3]; exact pure1_rel3 h0 hw (rel_min3 h0 hw s) A B C

theorem air_median3 (A B C : IntW w) : airIntr "median3" s #[ofW w A, ofW w B, ofW w C] =
    .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; .value (IntSpec.median3 s X Y Z))) := by
  simp only [airIntr, extract3]; exact pure1_rel3 h0 hw (rel_median3 h0 hw s) A B C

theorem air_clamp (A B C : IntW w) : airIntr "clamp" s #[ofW w A, ofW w B, ofW w C] =
    .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; .value (IntSpec.clamp s X Y Z))) := by
  simp only [airIntr, extract3]; exact pure1_rel3 h0 hw (rel_clamp h0 hw s) A B C

theorem air_mad_hi (A B C : IntW w) : airIntr "mad_hi" s #[ofW w A, ofW w B, ofW w C] =
    .ok (ofW w (do let X ← A; let Y ← B; let Z ← C; .value (IntSpec.madHi s X Y Z))) := by
  simp only [airIntr, extract3]; exact pure1_rel3 h0 hw (rel_madHi h0 hw s) A B C

theorem air_abs (A : IntW w) :
    airIntr "abs" s #[ofW w A] =
      .ok (ofW w (A >>= fun X => .value (IntSpec.airAbs s X))) := by
  simp only [airIntr]; exact pure1_rel1 h0 hw (rel_airAbs h0 hw s) A

/-- `air.extract_bits(x, off, bits)` on values with `off + bits ≤ w`. -/
theorem air_extract_bits (X : BitVec w) (v1 v2 : Nat) (o b : UInt64)
    (h : o.toNat + b.toNat ≤ w) :
    airIntr "extract_bits" s #[.int w (u64 X), .int v1 o, .int v2 b] =
      .ok (.int w (u64 (IntSpec.extractBits s X o.toNat b.toNat))) := by
  have hv : vecLen #[Val.int w (u64 X), .int v1 o, .int v2 b] = none :=
    vecLen_none (by simp [scalar_int])
  have hi : ints #[Val.int w (u64 X)] = .ok (some (w, #[u64 X])) :=
    ints_ofW1 (okW_of h0 hw) (.value X)
  simp (config := { decide := true }) only [airIntr, extractBits1, hv, get3_0, hi]
  show (match extractBits s w (u64 X) o.toNat b.toNat with
    | some r => ok1 w r
    | none => unsupported "extract_bits outside the value") = _
  rw [extractBits_eq hw s (rel_u64 hw X) _ _ h]; rfl

end AIR

end AIRLean.Sem.Int.V
