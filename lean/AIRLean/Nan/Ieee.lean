import AIRLean.Sem.FloatSpec

/-!
# Which IEEE operations make NaN or infinity from finite operands

IEEE `Float.Model.UnpackedFloat` facts backing `Nan/Birth.lean`: `add_fin0`..`ofInt_fin0`,
`div_nan`, `div_inf`, `rem_nan`, `sqrt_nan`, `pack_nan`, `unpack_pack`, `unpack_pack_nan`.
-/

namespace AIRLean.Nan
open Float.Model (Format)
open Float.Model.UnpackedFloat
open AIRLean.Sem.FloatSpec (UF fmt fmaU remU roundTo exactMul)
open AIRLean.IR (FKind)

def Fin0 : UF → Prop
  | .zero _ | .finite .. => True
  | _ => False

def IsZero : UF → Prop
  | .zero _ => True
  | _ => False

theorem rwa_fin0 (f : Format) (s : Sign) (m : Nat) (e : Int) (a : Accuracy) :
    Fin0 (roundWithAccuracy f s m e a) := by simp only [roundWithAccuracy]; split <;> trivial

theorem round_fin0 (f : Format) (s : Sign) (m : Nat) (e : Int) : Fin0 (round f s m e) :=
  rwa_fin0 ..

theorem normalize_fin0 (f : Format) (m e : Int) (s : Sign) : Fin0 (normalize f m e s) := by
  simp only [normalize]; split <;> first | trivial | exact round_fin0 ..

theorem add_fin0 {f : Format} {x y : UF} (hx : Fin0 x) (hy : Fin0 y) : Fin0 (add f x y) := by
  cases x <;> cases y <;> simp only [Fin0] at hx hy <;> simp only [add]
  all_goals first | trivial | (split <;> trivial) | exact normalize_fin0 ..

theorem sub_fin0 {f : Format} {x y : UF} (hx : Fin0 x) (hy : Fin0 y) : Fin0 (sub f x y) := by
  cases x <;> cases y <;> simp only [Fin0] at hx hy <;> simp only [sub]
  all_goals first | trivial | (split <;> trivial) | exact normalize_fin0 ..

theorem mul_fin0 {f : Format} {x y : UF} (hx : Fin0 x) (hy : Fin0 y) : Fin0 (mul f x y) := by
  cases x <;> cases y <;> simp only [Fin0] at hx hy <;> simp only [mul]
  all_goals first | trivial | exact rwa_fin0 ..

theorem exactMul_fin0 {x y : UF} (hx : Fin0 x) (hy : Fin0 y) : Fin0 (exactMul x y) := by
  cases x <;> cases y <;> simp only [Fin0] at hx hy <;> simp only [exactMul] <;> trivial

theorem fma_fin0 {f : Format} {a b c : UF} (ha : Fin0 a) (hb : Fin0 b) (hc : Fin0 c) :
    Fin0 (fmaU f a b c) := by
  simp only [fmaU]; split <;> first | exact round_fin0 .. | exact add_fin0 (exactMul_fin0 ha hb) hc

theorem div_fin0 {f : Format} {x y : UF} (hx : Fin0 x) (hy : Fin0 y) (hz : ¬ IsZero y) :
    Fin0 (div f x y) := by
  cases x <;> cases y <;> simp only [Fin0, IsZero] at hx hy hz <;> simp only [div]
  all_goals first | trivial | exact rwa_fin0 ..

private theorem fin0_contra {P : Prop} {u : UF} (hfin : ¬ P → Fin0 u) (hn : ¬ Fin0 u) : P :=
  Classical.byContradiction fun h => hn (hfin h)

theorem div_nan {f : Format} {x y : UF} (hx : Fin0 x) (hy : Fin0 y)
    (h : div f x y = .notANumber) : IsZero x ∧ IsZero y := by
  have hz : IsZero y := fin0_contra (div_fin0 hx hy) (by rw [h]; exact id)
  exact ⟨by cases x <;> cases y <;> simp_all [Fin0, IsZero, div], hz⟩

theorem div_inf {f : Format} {x y : UF} {s : Sign} (hx : Fin0 x) (hy : Fin0 y)
    (h : div f x y = .infinity s) : IsZero y :=
  fin0_contra (div_fin0 hx hy) (by rw [h]; exact id)

theorem rem_fin0 {f : Format} {x y : UF} (hx : Fin0 x) (hy : Fin0 y) (hz : ¬ IsZero y) :
    Fin0 (remU f x y) := by
  cases x <;> cases y <;> simp only [Fin0, IsZero] at hx hy hz <;> simp only [remU]
  all_goals first | trivial | (split <;> first | trivial | exact round_fin0 ..)

theorem rem_nan {f : Format} {x y : UF} (hx : Fin0 x) (hy : Fin0 y)
    (h : remU f x y = .notANumber) : IsZero y :=
  fin0_contra (rem_fin0 hx hy) (by rw [h]; exact id)

def NegFin : UF → Prop
  | .finite .negative .. => True
  | _ => False

theorem sqrt_fin0 {f : Format} {x : UF} (hx : Fin0 x) (hn : ¬ NegFin x) : Fin0 (sqrt f x) := by
  match x, hx, hn with
  | .zero _, _, _ => trivial
  | .finite .positive .., _, _ => exact rwa_fin0 ..
  | .finite .negative .., _, hn => exact absurd trivial hn

theorem sqrt_nan {f : Format} {x : UF} (hx : Fin0 x) (h : sqrt f x = .notANumber) : NegFin x :=
  fin0_contra (sqrt_fin0 hx) (by rw [h]; exact id)

theorem roundTo_fin0 {f : Format} {x : UF} (hx : Fin0 x) : Fin0 (roundTo f x) := by
  cases x <;> simp only [Fin0] at hx <;> simp only [roundTo] <;> first | trivial | exact round_fin0 ..

theorem ofInt_fin0 (f : Format) (n : Int) : Fin0 (ofInt f n) := normalize_fin0 ..

/-! ## From values to bit patterns -/

theorem unpack_nan {f : Format} {b : BitVec f.numBits} (h : unpack f b = .notANumber) :
    unpackExponent b = -1#_ ∧ unpackMantissa b ≠ 0#_ := by
  simp only [unpack] at h; repeat' (first | cases h | split at h)
  exact ⟨‹_›, ‹_›⟩

theorem pack_nan {f : Format} {u : UF} (h : unpack f (pack f u) = .notANumber) :
    u = .notANumber := by
  have ⟨he, hm⟩ := unpack_nan h
  have h4 : 4 ≤ 2 ^ f.exponentBits := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.he
  have hm1 : (-1#f.exponentBits).toNat = 2 ^ f.exponentBits - 1 := by
    rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
  have hne0 : (0#f.exponentBits) ≠ -1#_ := fun h0 => by
    have := congrArg BitVec.toNat h0; rw [hm1, BitVec.toNat_zero] at this; omega
  revert he hm
  fun_cases pack with
  | case1 => intros; rfl
  | case2 _ | case4 _ _ _ _ _ _ => intro _ hm; simp [packedInfinity] at hm
  | case3 _ | case6 _ _ _ _ _ _ _ _ =>
    intro he _; simp only [packedZero, unpackExponent_packComponents] at he; exact absurd he hne0
  | case5 _ _ _ _ _ _ h₁ h₂ =>
    intro he _; simp only [unpackExponent_packComponents] at he
    have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, hm1, Nat.mod_eq_of_lt (by omega)] at this; omega

theorem numBits_le (k : FKind) : (fmt k).numBits ≤ 64 := by cases k <;> decide

theorem unpack_pack (k : FKind) (u : UF) :
    Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = unpack (fmt k) (pack (fmt k) u) := by
  simp only [Sem.FloatSpec.unpack, Sem.FloatSpec.pack]; congr 1; apply BitVec.eq_of_toNat_eq
  have h1 := (pack (fmt k) u).isLt
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (numBits_le k)
  simp [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h2), Nat.mod_eq_of_lt h1]

theorem unpack_pack_nan (f : Format) : unpack f (pack f .notANumber) = .notANumber := by
  have hm : (1#f.mantissaBitsWithoutImplicit <<< (f.mantissaBitsWithoutImplicit - 1)) ≠ 0#_ := fun h => by
    have := congrArg BitVec.toNat h; have h1 := f.hm
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at this
    exact absurd this (Nat.ne_of_gt (Nat.two_pow_pos _))
  simp [pack, packedNaN, unpack, hm]

theorem fin0_ne_nan {u : UF} (h : Fin0 u) : u ≠ .notANumber := fun e => by rw [e] at h; exact h

end AIRLean.Nan
