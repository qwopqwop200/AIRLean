import AIRLean.Prove.DagSem
import AIRLean.Sem.Int

/-!
# Bit-width bounds for opaque float operations (`Opq.evalA_lt`)

Every `Sem.Float` operation returning format `k` produces a `UInt64` bit pattern strictly below
`2 ^ k.bits` whenever its float inputs are strictly below their formats' `2 ^ k.bits`, and every
integer conversion to width `w ≤ 64` produces a `UInt64` strictly below `2 ^ w`. Consequently,
an opaque DAG node of exact width `o.width` (`k.bits` for float `k`, `1` for predicates, `w` for
float-to-int) never loses bits modulo `2 ^ o.width` (`Opq.evalA_lt`, `u64_opq_eq`).
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Float

private theorem signBit_lt (k : FKind) : (signBit k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem absMask_lt (k : FKind) : (absMask k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem qnan_lt (k : FKind) : (qnan k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem one_lt (k : FKind) : (one k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem zeroOf_lt (k : FKind) (ng : Bool) : (zeroOf k ng).toNat < 2 ^ k.bits := by cases k <;> cases ng <;> decide
private theorem infOf_lt (k : FKind) (ng : Bool) : (infOf k ng).toNat < 2 ^ k.bits := by cases k <;> cases ng <;> decide

private theorem uint64_land_le_right (a b : UInt64) : (a &&& b).toNat ≤ b.toNat := by
  rw [UInt64.toNat_and]; exact Nat.and_le_right

private theorem and_signBit_lt (k : FKind) (x : UInt64) : (x &&& signBit k).toNat < 2 ^ k.bits :=
  Nat.lt_of_le_of_lt (uint64_land_le_right x (signBit k)) (signBit_lt k)

private theorem and_absMask_lt (k : FKind) (x : UInt64) : (x &&& absMask k).toNat < 2 ^ k.bits :=
  Nat.lt_of_le_of_lt (uint64_land_le_right x (absMask k)) (absMask_lt k)

private theorem xor_signBit_lt (k : FKind) {x : UInt64} (hx : x.toNat < 2 ^ k.bits) :
    (x ^^^ signBit k).toNat < 2 ^ k.bits := by
  rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow hx (signBit_lt k)

private abbrev RndBound (k : FKind) (rnd : Rnd) : Prop :=
  ∀ ng m e st, (rnd ng m e st).toNat < 2 ^ k.bits

private theorem roundE_lt (k : FKind) : RndBound k (roundE k) := by
  intro ng m e st
  by_cases hdb : k = .double
  · subst hdb; exact UInt64.toNat_lt _
  · have hsb : (signBit k).toNat + (infBits k).toNat < 2 ^ k.bits := by cases k <;> simp_all <;> decide
    have hlt64 : 2 ^ k.bits < 2 ^ 64 := by cases k <;> simp_all <;> decide
    have hsgn : (if ng = true then signBit k else (0 : UInt64)).toNat ≤ (signBit k).toNat := by cases ng <;> simp
    unfold roundE roundG; dsimp only
    split
    · omega
    · split
      · omega
      · split
        · rw [UInt64.toNat_add]; omega
        · split
          · rw [UInt64.toNat_add]; omega
          · rename_i hge; simp only [ge_iff_le, UInt64.le_iff_toNat_le] at hge
            rw [UInt64.toNat_add]; omega

private theorem roundBf_lt : RndBound .bfloat roundBf := fun ng m e st => by
  unfold roundBf; split; exact zeroOf_lt .bfloat ng; exact roundE_lt .bfloat ng m e st

private theorem rndFor_lt (k : FKind) : RndBound k (rndFor k) := by
  cases k with | bfloat => exact roundBf_lt | half | float | double => exact roundE_lt _

private theorem flush_lt (k : FKind) {x : UInt64} (hx : x.toNat < 2 ^ k.bits) :
    (flush k x).toNat < 2 ^ k.bits := by
  unfold flush; split; exact and_signBit_lt k x; exact hx

private theorem cond_flush_lt (c : Bool) (k : FKind) {x : UInt64} (hx : x.toNat < 2 ^ k.bits) :
    (if c then flush k x else x).toNat < 2 ^ k.bits := by
  split; exact flush_lt k hx; exact hx

private theorem fz32_lt (k : FKind) (ftz : Bool) {x : UInt64} (hx : x.toNat < 2 ^ k.bits) :
    (fz32 k ftz x).toNat < 2 ^ k.bits := cond_flush_lt _ k hx

private theorem tinyFix_lt (k : FKind) {r : UInt64} (hr : r.toNat < 2 ^ k.bits) (t : Unit → Bool) :
    (tinyFix k r t).toNat < 2 ^ k.bits := by
  unfold tinyFix; split; exact and_signBit_lt k r; exact hr

private theorem zero_lt (k : FKind) : (0 : UInt64).toNat < 2 ^ k.bits := by
  simp only [UInt64.toNat_zero]; exact Nat.two_pow_pos _

local syntax "fbound" (ident)? : tactic
local macro_rules
  | `(tactic| fbound) =>
    `(tactic| repeat' (first
      | dsimp only | split
      | with_reducible exact qnan_lt _
      | with_reducible exact infOf_lt _ _
      | with_reducible exact zeroOf_lt _ _
      | with_reducible exact one_lt _
      | with_reducible exact zero_lt _
      | assumption))
  | `(tactic| fbound $h:ident) =>
    `(tactic| repeat' (first
      | dsimp only | split
      | with_reducible exact $h ..
      | with_reducible exact qnan_lt _
      | with_reducible exact infOf_lt _ _
      | with_reducible exact zeroOf_lt _ _
      | with_reducible exact one_lt _
      | with_reducible exact zero_lt _
      | assumption))

private theorem addFin_lt {k : FKind} {rnd : Rnd} (hr : RndBound k rnd) (sa : Bool) (ma : UInt64)
    (ea : Int) (sb : Bool) (mb : UInt64) (eb : Int) :
    (addFin rnd sa ma ea sb mb eb).toNat < 2 ^ k.bits := by
  unfold addFin; fbound hr

private theorem addR_lt {k : FKind} {rnd : Rnd} (hr : RndBound k rnd) {a b : UInt64}
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (addR k rnd a b).toNat < 2 ^ k.bits := by
  unfold addR; fbound; exact addFin_lt hr ..

private theorem mulR_lt {k : FKind} {rnd : Rnd} (hr : RndBound k rnd) (a b : UInt64) :
    (mulR k rnd a b).toNat < 2 ^ k.bits := by
  unfold mulR; fbound hr

private theorem divR_lt {k : FKind} {rnd : Rnd} (hr : RndBound k rnd) (a b : UInt64) :
    (divR k rnd a b).toNat < 2 ^ k.bits := by
  unfold divR; fbound hr

private theorem remR_lt {k : FKind} {rnd : Rnd} (hr : RndBound k rnd) (a b : UInt64) :
    (remR k rnd a b).toNat < 2 ^ k.bits := by
  unfold remR; fbound hr

private theorem ieeeBin_lt (op : FBin) {k : FKind} {rnd : Rnd} (hr : RndBound k rnd)
    {a b : UInt64} (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (ieeeBin op k rnd a b).toNat < 2 ^ k.bits := by
  cases op with
  | add => exact addR_lt hr ha hb
  | sub => exact addR_lt hr ha (xor_signBit_lt k hb)
  | mul => exact mulR_lt hr a b
  | div => exact divR_lt hr a b
  | rem => exact remR_lt hr a b

private theorem sqrtR_lt {k : FKind} {rnd : Rnd} (hr : RndBound k rnd) {a : UInt64}
    (ha : a.toNat < 2 ^ k.bits) : (sqrtR k rnd a).toNat < 2 ^ k.bits := by
  unfold sqrtR; fbound hr

private theorem fmaR_lt {k : FKind} {rnd : Rnd} (hr : RndBound k rnd) {a b c : UInt64}
    (hc : c.toNat < 2 ^ k.bits) : (fmaR k rnd a b c).toNat < 2 ^ k.bits := by
  unfold fmaR; fbound; all_goals exact addFin_lt hr ..

private theorem cvtR_lt (k ko : FKind) {rnd : Rnd} (hr : RndBound ko rnd) (a : UInt64) :
    (cvtR k ko rnd a).toNat < 2 ^ ko.bits := by
  unfold cvtR; fbound hr

private theorem ofIntR_lt {k : FKind} {rnd : Rnd} (hr : RndBound k rnd) (ng : Bool) (mag : UInt64) :
    (ofIntR rnd ng mag).toNat < 2 ^ k.bits := by
  unfold ofIntR; split <;> exact hr ..

private theorem binop_lt (op : FBin) (k : FKind) (ftz : Bool) {a b : UInt64}
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (binop op k ftz a b).bits.toNat < 2 ^ k.bits := by
  cases k with
  | double => exact UInt64.toNat_lt _
  | half => exact ieeeBin_lt op (roundE_lt .half) ha hb
  | float =>
    unfold binop; dsimp only; split
    · exact tinyFix_lt .float (flush_lt .float
        (ieeeBin_lt op (roundE_lt .float) (flush_lt .float ha) (flush_lt .float hb))) _
    · exact ieeeBin_lt op (roundE_lt .float) ha hb
  | bfloat =>
    exact ieeeBin_lt op roundBf_lt (cond_flush_lt _ .bfloat ha) (cond_flush_lt _ .bfloat hb)

private theorem wrapBin_lt (op : FBin) (k : FKind) (ftz : Bool) {a b : UInt64}
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (wrapBin op k ftz a b).bits.toNat < 2 ^ k.bits := by
  cases k with
  | double => exact UInt64.toNat_lt _
  | half | bfloat | float =>
    exact fz32_lt _ ftz (ieeeBin_lt op (rndFor_lt _) (fz32_lt _ ftz ha) (fz32_lt _ ftz hb))

private theorem fma_lt (k : FKind) (ftz : Bool) {a b c : UInt64}
    (hc : c.toNat < 2 ^ k.bits) : (fma k ftz a b c).bits.toNat < 2 ^ k.bits := by
  cases k with
  | double => exact UInt64.toNat_lt _
  | half => exact fmaR_lt (roundE_lt .half) hc
  | float =>
    exact tinyFix_lt .float
      (cond_flush_lt _ .float (fmaR_lt (roundE_lt .float) (cond_flush_lt _ .float hc))) _
  | bfloat =>
    have hvia : RndBound .bfloat (fun ng m e st =>
        let r := roundE .float ng m e st
        if r &&& 0x7F800000 == 0 then zeroOf .bfloat ng else cvtR .float .bfloat (roundE .bfloat) r) := by
      intro ng m e st; dsimp only; split
      · exact zeroOf_lt .bfloat _
      · exact cvtR_lt .float .bfloat (roundE_lt .bfloat) _
    exact tinyFix_lt .bfloat (fmaR_lt hvia (cond_flush_lt _ .bfloat hc)) _

private theorem fcvt_lt (k ko : FKind) (fzi fzo : Bool) (a : UInt64) :
    (fcvt k ko fzi fzo a).toNat < 2 ^ ko.bits :=
  cond_flush_lt fzo ko (cvtR_lt k ko (rndFor_lt ko) _)

private theorem itof_lt (s : Bool) (w : Nat) (ko : FKind) (x : UInt64) :
    (itof s w ko x).bits.toNat < 2 ^ ko.bits := by
  unfold itof; dsimp only
  generalize (s && (x >>> (w - 1).toUInt64) &&& 1 == 1) = ng
  generalize (if ng = true then (0 - x) &&& mask w else x) = mag
  split
  · rename_i hc
    have hko : ko = .half := by simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.2
    subst hko; exact infOf_lt .half _
  · exact ofIntR_lt (rndFor_lt ko) _ _

private theorem intBits_lt {w : Nat} (hw : w ≤ 64) (v : Int) :
    (intBits w v).toNat < 2 ^ w := by
  unfold intBits
  have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
  have h1 : (v % (2 ^ w : Int)).toNat < 2 ^ w := by
    have hp : (0 : Int) < (2 : Int) ^ w := by exact_mod_cast Nat.two_pow_pos w
    have hlt := Int.emod_lt_of_pos v hp
    have hge := Int.emod_nonneg v (Int.ne_of_gt hp)
    rw [show (2 : Int) ^ w = ((2 ^ w : Nat) : Int) by simp] at hlt
    exact (Int.toNat_lt hge).mpr hlt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 hpow)]; exact h1

private theorem fptoi_lt (s : Bool) {w : Nat} (hw : w ≤ 64) (k : FKind) (a : UInt64) :
    ((fptoi s w k a).getD 0).toNat < 2 ^ w := by
  unfold fptoi
  cases truncI k a with
  | none => simp only [Option.getD_none, UInt64.toNat_zero]; exact Nat.two_pow_pos w
  | some v =>
    dsimp only
    generalize (if s = true then decide (-(2 ^ (w - 1) : Int) ≤ v) && decide (v < 2 ^ (w - 1))
      else decide (0 ≤ v) && decide (v < 2 ^ w)) = ok
    split
    · exact intBits_lt hw v
    · simp only [Option.getD_none, UInt64.toNat_zero]; exact Nat.two_pow_pos w

private theorem fsat_lt (s : Bool) {w : Nat} (hw : w ≤ 64) (k : FKind) (ftz : Bool) (a : UInt64) :
    (fsat s w k ftz a).toNat < 2 ^ w := by
  unfold fsat; dsimp only; split
  · rename_i h1; obtain rfl : w = 1 := beq_iff_eq.mp h1; split <;> decide
  · exact intBits_lt hw _

private theorem minmax_lt (isMax tieFirst : Bool) (k : FKind) (ftz : Bool) {a b : UInt64}
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (minmax isMax tieFirst k ftz a b).toNat < 2 ^ k.bits := by
  unfold minmax; fbound

private theorem roundInt_lt (m : RMode) (k : FKind) {a : UInt64} (ha : a.toNat < 2 ^ k.bits) :
    (roundInt m k a).toNat < 2 ^ k.bits := by
  unfold roundInt; dsimp only; split
  · exact ha
  · have hbody : ∀ R : UInt64,
        (if (R == 0) = true then (if (m == .away) = true then (0 : UInt64) else zeroOf k (neg k a))
         else roundE k (neg k a) R 0 false).toNat < 2 ^ k.bits := by
      intro R; split; (split; exact zero_lt k; exact zeroOf_lt k _); exact roundE_lt k ..
    exact hbody _

private theorem roundOp_lt (m : RMode) (kn : Bool) (k : FKind) (ftz : Bool) {a : UInt64}
    (ha : a.toNat < 2 ^ k.bits) : (roundOp m kn k ftz a).bits.toNat < 2 ^ k.bits := by
  unfold roundOp; have hf := fz32_lt k ftz ha; fbound; exact roundInt_lt m k hf

private theorem saturate_lt (k : FKind) (ftz : Bool) {a : UInt64} (ha : a.toNat < 2 ^ k.bits) :
    (saturate k ftz a).toNat < 2 ^ k.bits := by
  unfold saturate; fbound; exact fz32_lt k ftz ha

private theorem sqrt_lt (k : FKind) (ftz : Bool) {a : UInt64} (ha : a.toNat < 2 ^ k.bits) :
    (AIRLean.Sem.Float.sqrt k ftz a).bits.toNat < 2 ^ k.bits := by
  cases k with
  | double => exact UInt64.toNat_lt _
  | half | bfloat | float =>
    exact fz32_lt _ ftz (sqrtR_lt (rndFor_lt _) (fz32_lt _ ftz ha))

private theorem fdim_lt (k : FKind) (ftz : Bool) {a b : UInt64}
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (fdim k ftz a b).bits.toNat < 2 ^ k.bits := by
  unfold fdim; fbound; exact wrapBin_lt .sub k ftz ha hb

private theorem fmod_lt (k : FKind) (ftz : Bool) {a b : UInt64}
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (fmod k ftz a b).bits.toNat < 2 ^ k.bits := by
  unfold fmod; dsimp only
  have hr := wrapBin_lt .rem k ftz ha hb
  cases k with
  | half => dsimp only; split; exact Nat.two_pow_pos _; exact hr
  | float => dsimp only; split; exact ha; exact hr
  | bfloat | double => exact hr

private theorem step_lt (k : FKind) (ftz : Bool) (a b : UInt64) :
    (Float.step k ftz a b).toNat < 2 ^ k.bits := by
  unfold Float.step; fbound

/-- Every opaque operation produces a `UInt64` strictly below `2 ^ o.width` when `o.width ≤ 64`
and its operands fit in their `o.argWidth`. -/
theorem Opq.eval_lt (o : Opq) (hw : o.width ≤ 64) {x y z : UInt64}
    (hx : x.toNat < 2 ^ o.argWidth 0) (hy : y.toNat < 2 ^ o.argWidth 1)
    (hz : z.toNat < 2 ^ o.argWidth 2) :
    (o.eval x y z).toNat < 2 ^ o.width := by
  cases o with
  | fbin op k ftz => exact binop_lt op k ftz hx hy
  | fcmp p k ftz => simp only [Opq.eval, Opq.width]; split <;> decide
  | fneg k => exact xor_signBit_lt k hx
  | fma k ftz => exact fma_lt k ftz hz
  | fpext k ko ftz => exact fcvt_lt k ko _ _ x
  | fptrunc k ko ftz => exact fcvt_lt k ko _ _ x
  | itof s w ko => exact itof_lt s w ko x
  | ftoiOk s w k => simp only [Opq.eval, Opq.width]; split <;> decide
  | ftoi s w k => exact fptoi_lt s hw k x
  | fconvert k ko ftz => exact fcvt_lt k ko _ _ x
  | airItof s w ko ftz => exact fz32_lt ko ftz (itof_lt s w ko x)
  | fsatI s w k ftz => exact fsat_lt s hw k ftz x
  | fabs k => exact and_absMask_lt k x
  | fminmax mx k ftz => exact minmax_lt mx false k ftz hx hy
  | fround m kn k ftz => exact roundOp_lt m kn k ftz hx
  | fsat k ftz => exact saturate_lt k ftz hx
  | fclamp k ftz => exact minmax_lt false false k ftz (minmax_lt true false k ftz hx hy) hz
  | fmax3 mx k ftz => exact minmax_lt mx false k ftz (minmax_lt mx false k ftz hx hy) hz
  | fmedian3 k ftz =>
    exact minmax_lt false true k ftz (minmax_lt true false k ftz hx hy)
      (minmax_lt true true k ftz (minmax_lt false false k ftz hx hy) hz)
  | fsqrt k ftz => exact sqrt_lt k ftz hx
  | fdim k ftz => exact fdim_lt k ftz hx hy
  | fmod k ftz => exact fmod_lt k ftz hx hy
  | fstep k ftz => exact step_lt k ftz x y
  | fdivide k ftz =>
    simp only [Opq.eval, Opq.width]; split
    · exact binop_lt .div k ftz hx hy
    · exact wrapBin_lt .div k ftz hx hy
  | fpick mx fz k =>
    simp only [Opq.eval, Opq.width, Group.fpick]
    repeat (first | dsimp only | split | exact qnan_lt k | exact hx | exact hy)
  | fflush k => exact flush_lt k hx
  | mmaFma32 ftz =>
    simp only [Opq.eval, Opq.width, Group.fmaF32]
    split
    · have hfin : ∀ a b c : UInt64, (Group.fma32Fin a b c ftz).toNat < 2 ^ FKind.bits .float := by
        intro a b c
        unfold Group.fma32Fin
        dsimp only
        split
        · exact Nat.lt_of_le_of_lt (uint64_land_le_right _ 0x80000000) (by decide)
        · exact UInt32.toNat_lt _
      split
      · exact flush_lt .float (hfin _ _ _)
      · exact hfin _ _ _
    · exact fma_lt .float ftz hz
  | mmaCvtF32 k => exact cvtR_lt k .float (roundE_lt .float) x
  | mmaCvtBf => exact cvtR_lt .float .bfloat roundBf_lt x

private theorem u64_arg_lt (V : Nat → PBV) (a : Arg) {w : Nat} (hw : w ≤ 64) :
    (UInt64.ofNat (a.val V w).toNat).toNat < 2 ^ w := by
  have hlt := (a.val V w).isLt
  have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
  exact hlt

/-- `Opq.evalA` always produces a `UInt64` strictly below `2 ^ o.width` when the result and
operand widths fit in 64 bits. -/
theorem Opq.evalA_lt (o : Opq) (V : Nat → PBV) (a b c : Arg)
    (hw : o.width ≤ 64) (ha : o.argWidth 0 ≤ 64) (hb : o.argWidth 1 ≤ 64) (hc : o.argWidth 2 ≤ 64) :
    (o.evalA V a b c).toNat < 2 ^ o.width :=
  o.eval_lt hw (u64_arg_lt V a ha) (u64_arg_lt V b hb) (u64_arg_lt V c hc)

/-- An opaque node's `u64` value at its own exact width `o.width` equals `o.evalA` without
wrapping or loss of high bits. -/
theorem u64_opq_eq {o : Opq} {V : Nat → PBV} {a b c r : Arg}
    (hw : o.width ≤ 64) (ha : o.argWidth 0 ≤ 64) (hb : o.argWidth 1 ≤ 64) (hc : o.argWidth 2 ≤ 64)
    (hr : (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width) :
    AIRLean.Sem.Int.u64 (r.val V o.width) = o.evalA V a b c := by
  have hlt := o.evalA_lt V a b c hw ha hb hc
  rw [Nat.mod_eq_of_lt hlt] at hr
  apply UInt64.toNat_inj.mp
  unfold AIRLean.Sem.Int.u64
  rw [hr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

end AIRLean.Prove
