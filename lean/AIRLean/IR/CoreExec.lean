import AIRLean.IR.CoreExecDefs
import AIRLean.IR.Lower
import AIRLean.Sem.IntVProof
import AIRLean.Symb.ProofUtil

/-!
# Soundness Proofs for the Shared Symbolic BV Execution Core (`AIRLean.IR.CoreExec`)

Proof-only module (NEVER imported by `AirleanBin` or any runtime `*Defs`/`SymEval` module).
Provides:
1. Pure `BitVec` overflow, shift-exactness, and division-equivalence lemmas (`noOvf_sadd_iff`,
   `noOvf_uadd_iff`, `noOvf_ssub_iff`, `noOvf_usub_iff`, `noOvf_smul_iff`, `noOvf_umul_iff`,
   `sshiftRight_shiftLeft`, `smtSDiv_eq_sdiv`, `smtUDiv_eq_udiv`).
2. `BvLogic M` and `BvOps.Sound L V B`: parametric weakest-precondition logic relating any
   `BvOps M` implementation (`SymEval`'s `B.node` or `Prove`'s `Dag` smart constructors) to
   exact `BitVec` / `Node.sem` semantics.
3. Single shared soundness proofs for `noOvfCond`, `shiftInRangeCond`, `shlOvfCond`,
   `shrExactCond`, `divZeroCond`, `sdivOvfCond`, `divExactCond`, `oob66Cond`, `icmpCore`,
   `icastCore`, and `intBinCore` (`intBinCore_sound`).
-/

namespace AIRLean.IR.CoreExec
open AIRLean.IR AIRLean.Symb AIRLean.Sem
open AIRLean.Sem.Int.V (binSpec)

/-! ## 1. Pure BitVec Algebra Lemmas -/

private theorem toInt_bounds {w : Nat} (x : BitVec w) :
    -(2 ^ (w - 1) : Int) ≤ x.toInt ∧ x.toInt < 2 ^ (w - 1) :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

private theorem pow2_succ_sub {w : Nat} (hw : 0 < w) : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
  cases w with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]

private theorem ipow2_succ_sub {w : Nat} (hw : 0 < w) : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
  cases w with | zero => omega | succ k => simp [Int.pow_succ, Int.mul_comm]

private theorem bmod_pow2_eq {w : Nat} (hw : 0 < w) {n : Int}
    (h1 : -(2 ^ (w - 1) : Int) ≤ n) (h2 : n < 2 ^ (w - 1)) : n.bmod (2 ^ w) = n := by
  have hcast : ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
    rw [pow2_succ_sub hw]; simp
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem signedBinNoOvf_bv {w w' : Nat} (hw : 0 < w) (hww' : w ≤ w')
    (f : Int → Int → Int) (bv : ∀ {k}, BitVec k → BitVec k → BitVec k) (x y : BitVec w)
    (hsem : ∀ {k} (a b : BitVec k), (bv a b).toInt = (f a.toInt b.toInt).bmod (2 ^ k))
    (hfitW' : -(2 ^ (w' - 1) : Int) ≤ f x.toInt y.toInt ∧ f x.toInt y.toInt < 2 ^ (w' - 1)) :
    (bv (x.signExtend w') (y.signExtend w') == (bv x y).signExtend w') =
      decide (-(2 ^ (w - 1) : Int) ≤ f x.toInt y.toInt ∧ f x.toInt y.toInt < 2 ^ (w - 1)) := by
  have hwide : (bv (x.signExtend w') (y.signExtend w')).toInt = f x.toInt y.toInt := by
    rw [hsem, BitVec.toInt_signExtend_of_le hww', BitVec.toInt_signExtend_of_le hww']
    exact bmod_pow2_eq (by omega) hfitW'.1 hfitW'.2
  have hse : ((bv x y).signExtend w').toInt = (bv x y).toInt := BitVec.toInt_signExtend_of_le hww'
  have heq : (bv (x.signExtend w') (y.signExtend w') = (bv x y).signExtend w') ↔
      (-(2 ^ (w - 1) : Int) ≤ f x.toInt y.toInt ∧ f x.toInt y.toInt < 2 ^ (w - 1)) :=
    ⟨fun h => by rw [show f x.toInt y.toInt = (bv x y).toInt by rw [← hwide, ← hse, h]]; exact toInt_bounds _,
     fun ⟨h1, h2⟩ => BitVec.eq_of_toInt_eq (by rw [hwide, hse, hsem, bmod_pow2_eq hw h1 h2])⟩
  by_cases hc : bv (x.signExtend w') (y.signExtend w') = (bv x y).signExtend w'
  · rw [beq_iff_eq.mpr hc, decide_eq_true (heq.mp hc)]
  · rw [beq_false_of_ne hc, decide_eq_false (mt heq.mpr hc)]

theorem noOvf_sadd_iff {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    (x.signExtend (w + 1) + y.signExtend (w + 1) == (x + y).signExtend (w + 1)) =
      !(x.saddOverflow y) := by
  have hpow := ipow2_succ_sub hw; have hx := toInt_bounds x; have hy := toInt_bounds y
  rw [signedBinNoOvf_bv (w' := w + 1) hw (by omega) (· + ·) (· + ·) x y
    (fun a b => BitVec.toInt_add a b) ⟨by simp; omega, by simp; omega⟩]
  unfold BitVec.saddOverflow
  by_cases h : -(2 ^ (w - 1) : Int) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ (w - 1) <;>
    simp [h] <;> omega

theorem noOvf_ssub_iff {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    (x.signExtend (w + 1) - y.signExtend (w + 1) == (x - y).signExtend (w + 1)) =
      !(x.ssubOverflow y) := by
  have hpow := ipow2_succ_sub hw; have hx := toInt_bounds x; have hy := toInt_bounds y
  rw [signedBinNoOvf_bv (w' := w + 1) hw (by omega) (· - ·) (· - ·) x y
    (fun a b => @BitVec.toInt_sub _ a b) ⟨by simp; omega, by simp; omega⟩]
  unfold BitVec.ssubOverflow
  by_cases h : -(2 ^ (w - 1) : Int) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ (w - 1) <;>
    simp [h] <;> omega

theorem noOvf_smul_iff {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    (x.signExtend (2 * w) * y.signExtend (2 * w) == (x * y).signExtend (2 * w)) =
      !(x.smulOverflow y) := by
  by_cases hw1 : w = 1
  · subst hw1; revert x y; decide
  · have hx := toInt_bounds x; have hy := toInt_bounds y
    have hpow2 : (2 : Int) ^ (2 * w - 1) = 2 * ((2 : Int) ^ (w - 1) * (2 : Int) ^ (w - 1)) := by
      rw [show 2 * w - 1 = 1 + ((w - 1) + (w - 1)) by omega, Int.pow_add, Int.pow_add]; simp
    have hm : (0 : Int) < (2 : Int) ^ (w - 1) := by
      have : (0 : Nat) < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
      have : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
      omega
    have hprod : (x.toInt * y.toInt).natAbs ≤ ((2 : Int) ^ (w - 1)).natAbs * ((2 : Int) ^ (w - 1)).natAbs := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
    have hsq : ((2 : Int) ^ (w - 1) * (2 : Int) ^ (w - 1)) =
        ((((2 : Int) ^ (w - 1)).natAbs * ((2 : Int) ^ (w - 1)).natAbs : Nat) : Int) := by
      rw [show ((2 : Int) ^ (w - 1)) = (((2 : Int) ^ (w - 1)).natAbs : Int) by omega]; simp
    have hpos_sq : (0 : Int) < (2 : Int) ^ (w - 1) * (2 : Int) ^ (w - 1) := Int.mul_pos hm hm
    rw [signedBinNoOvf_bv (w' := 2 * w) hw (by omega) (· * ·) (· * ·) x y
      (fun a b => BitVec.toInt_mul a b) ⟨by omega, by omega⟩]
    unfold BitVec.smulOverflow
    by_cases h : -(2 ^ (w - 1) : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ (w - 1) <;>
      simp [h] <;> omega

theorem noOvf_uadd_iff {w : Nat} (x y : BitVec w) :
    (x.setWidth (w + 1) + y.setWidth (w + 1) == (x + y).setWidth (w + 1)) =
      !(x.uaddOverflow y) := by
  have hx := x.isLt; have hy := y.isLt
  have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  have h1 : (x.setWidth (w + 1) + y.setWidth (w + 1)).toNat = x.toNat + y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have h2 : ((x + y).setWidth (w + 1)).toNat = (x.toNat + y.toNat) % 2 ^ w := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_add,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (by omega))]
  have hiff : (x.setWidth (w + 1) + y.setWidth (w + 1) = (x + y).setWidth (w + 1)) ↔
      x.toNat + y.toNat < 2 ^ w :=
    ⟨fun h => by have := congrArg BitVec.toNat h; rw [h1, h2] at this
                 have := Nat.mod_lt (x.toNat + y.toNat) (Nat.two_pow_pos w); omega,
     fun h => BitVec.eq_of_toNat_eq (by rw [h1, h2, Nat.mod_eq_of_lt h])⟩
  unfold BitVec.uaddOverflow
  by_cases hc : x.toNat + y.toNat < 2 ^ w
  · rw [beq_iff_eq.mpr (hiff.mpr hc)]; simp; omega
  · rw [beq_false_of_ne (mt hiff.mp hc)]; simp; omega

theorem noOvf_usub_iff {w : Nat} (x y : BitVec w) :
    (x.setWidth (w + 1) - y.setWidth (w + 1) == (x - y).setWidth (w + 1)) =
      !(x.usubOverflow y) := by
  have hx := x.isLt; have hy := y.isLt
  have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  have h1 : (x.setWidth (w + 1) - y.setWidth (w + 1)).toNat =
      (2 ^ (w + 1) - y.toNat + x.toNat) % 2 ^ (w + 1) := by
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
  have h2 : ((x - y).setWidth (w + 1)).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (by omega))]
  have hiff : (x.setWidth (w + 1) - y.setWidth (w + 1) = (x - y).setWidth (w + 1)) ↔
      y.toNat ≤ x.toNat := by
    constructor
    · intro h
      have heq := congrArg BitVec.toNat h; rw [h1, h2] at heq
      by_cases hle : y.toNat ≤ x.toNat
      · exact hle
      · rw [Nat.mod_eq_of_lt (by omega : 2 ^ (w + 1) - y.toNat + x.toNat < 2 ^ (w + 1))] at heq
        have hm := Nat.mod_lt (2 ^ w - y.toNat + x.toNat) (Nat.two_pow_pos w); omega
    · intro hle
      apply BitVec.eq_of_toNat_eq; rw [h1, h2]
      have ha : 2 ^ (w + 1) - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ (w + 1) := by omega
      have hb : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
      rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold BitVec.usubOverflow
  by_cases hc : y.toNat ≤ x.toNat
  · rw [beq_iff_eq.mpr (hiff.mpr hc)]; simp; omega
  · rw [beq_false_of_ne (mt hiff.mp hc)]; simp; omega

theorem noOvf_umul_iff {w : Nat} (x y : BitVec w) :
    (x.setWidth (2 * w) * y.setWidth (2 * w) == (x * y).setWidth (2 * w)) =
      !(x.umulOverflow y) := by
  have hx := x.isLt; have hy := y.isLt
  have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [Nat.two_mul, Nat.pow_add]
  have hle : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ (2 * w) := by
    rw [h2w]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have h1 : (x.setWidth (2 * w) * y.setWidth (2 * w)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
      Nat.mod_eq_of_lt hprod]
  have h2 : ((x * y).setWidth (2 * w)).toNat = (x.toNat * y.toNat) % 2 ^ w := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) hle)]
  have hiff : (x.setWidth (2 * w) * y.setWidth (2 * w) = (x * y).setWidth (2 * w)) ↔
      x.toNat * y.toNat < 2 ^ w :=
    ⟨fun h => by have := congrArg BitVec.toNat h; rw [h1, h2] at this
                 have := Nat.mod_lt (x.toNat * y.toNat) (Nat.two_pow_pos w); omega,
     fun h => BitVec.eq_of_toNat_eq (by rw [h1, h2, Nat.mod_eq_of_lt h])⟩
  unfold BitVec.umulOverflow
  by_cases hc : x.toNat * y.toNat < 2 ^ w
  · rw [beq_iff_eq.mpr (hiff.mpr hc)]; simp; omega
  · rw [beq_false_of_ne (mt hiff.mp hc)]; simp; omega

theorem sshiftRight_shiftLeft {w : Nat} (x : BitVec w) (n : Nat) :
    (x.sshiftRight n) <<< n = (x >>> n) <<< n := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
  by_cases h : i < n
  · simp [h]
  · have : n + (i - n) < w := by omega
    simp [h, this]

theorem smtSDiv_eq_sdiv {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) : x.smtSDiv y = x.sdiv y := by
  unfold BitVec.smtSDiv BitVec.sdiv BitVec.smtUDiv
  cases x.msb <;> cases y.msb <;> simp <;> intro h <;> exact absurd h hy

theorem smtUDiv_eq_udiv {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) : x.smtUDiv y = x / y := by
  simp [BitVec.smtUDiv, hy]

theorem intMinArg_val (V : Nat → PBV) (w : Nat) : (intMinArg w).val V w = BitVec.intMin w :=
  BitVec.eq_of_toNat_eq (by simp [intMinArg, Arg.val, BitVec.intMin, BitVec.toNat_twoPow])

theorem onesArg_val (V : Nat → PBV) (w : Nat) : (onesArg w).val V w = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  have := Nat.two_pow_pos w
  simp only [onesArg, Arg.val, BitVec.toNat_ofNat, BitVec.toNat_allOnes]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## 2. Parametric BV Weakest-Precondition Logic & `BvOps.Sound` -/

/-- State-threaded weakest-precondition logic for monadic BV builders `M`, instantiated by both
`SymEval`'s `StateM B` (PR-5) and `Prove`'s `SM` / `WpG` (PR-6). -/
structure BvLogic (M : Type → Type) [Monad M] where
  Wp      : {α : Type} → M α → (α → Prop) → Prop
  wp_pure : ∀ {α : Type} {a : α} {P : α → Prop}, P a → Wp (pure a) P
  wp_seq  : ∀ {α β : Type} {m : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop},
    Wp m P → (∀ a, Wp (f a) (fun b => P a → Q b)) → Wp (m >>= f) Q
  wp_mono : ∀ {α : Type} {m : M α} {P Q : α → Prop},
    Wp m P → (∀ a, P a → Q a) → Wp m Q

/-- Soundness of a `BvOps M` implementation with respect to logic `L` and node valuation `V`. -/
structure BvOps.Sound {M : Type → Type} [Monad M]
    (L : BvLogic M) (V : Nat → PBV) (B : BvOps M) : Prop where
  bin : ∀ (op : Symb.Op), op ≠ .var → ∀ (w : Nat) (a b : Arg),
    L.Wp (B.bin op w a b) fun r =>
      r.val V w = ({ op, w, a, b } : Node).sem 0 (fun _ => 0) V
  cmp : ∀ (op : Symb.Op), op ≠ .var → ∀ (aw : Nat) (a b : Arg),
    L.Wp (B.cmp op aw a b) fun r =>
      r.val V 1 = ({ op, w := 1, aw, a, b } : Node).sem 0 (fun _ => 0) V
  not1 : ∀ (a : Arg),
    L.Wp (B.not1 a) fun r =>
      (r.val V 1).getLsbD 0 = !((a.val V 1).getLsbD 0)
  and1 : ∀ (a b : Arg),
    L.Wp (B.and1 a b) fun r =>
      (r.val V 1).getLsbD 0 = ((a.val V 1).getLsbD 0 && (b.val V 1).getLsbD 0)
  or1 : ∀ (a b : Arg),
    L.Wp (B.or1 a b) fun r =>
      (r.val V 1).getLsbD 0 = ((a.val V 1).getLsbD 0 || (b.val V 1).getLsbD 0)
  eqN : ∀ (w : Nat) (a b : Arg),
    L.Wp (B.eqN w a b) fun r =>
      (r.val V 1).getLsbD 0 = (a.val V w == b.val V w)
  zext : ∀ (aw w : Nat) (a : Arg),
    L.Wp (B.zext aw w a) fun r =>
      r.val V w = (a.val V aw).setWidth w
  sext : ∀ (aw w : Nat) (a : Arg),
    L.Wp (B.sext aw w a) fun r =>
      r.val V w = (a.val V aw).signExtend w
  extract : ∀ (aw lo w : Nat) (a : Arg),
    L.Wp (B.extract aw lo w a) fun r =>
      r.val V w = (a.val V aw).extractLsb' lo w
  ite : ∀ (w : Nat) (c a b : Arg),
    L.Wp (B.ite w c a b) fun r =>
      r.val V w = bif (c.val V 1).getLsbD 0 then a.val V w else b.val V w

/-! ## 3. Shared Builder Soundness Theorems -/

section BuilderProofs
variable {M : Type → Type} [Monad M] {L : BvLogic M} {V : Nat → PBV} {B : BvOps M}

private theorem bv1_of_lsb {r : BitVec 1} {b : Bool} (h : r.getLsbD 0 = b) :
    r = BitVec.ofBool b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst this; rw [h]; cases b <;> rfl

theorem noOvfCond_sound (hB : B.Sound L V) (signed : Bool) (op : Symb.Op) (hn : op ≠ .var)
    (w v : Nat) (x y r : Arg)
    (F : BitVec v → BitVec v → BitVec v)
    (hop : ∀ a b, ({ op, w := v, a, b } : Node).sem 0 (fun _ => 0) V = F (a.val V v) (b.val V v)) :
    L.Wp (noOvfCond B signed op w v x y r) fun c =>
      (c.val V 1).getLsbD 0 =
        (if signed then
          F ((x.val V w).signExtend v) ((y.val V w).signExtend v) == (r.val V w).signExtend v
         else
          F ((x.val V w).setWidth v) ((y.val V w).setWidth v) == (r.val V w).setWidth v) := by
  unfold noOvfCond
  cases signed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact L.wp_seq (hB.zext w v x) fun _ => L.wp_seq (hB.zext w v y) fun _ =>
      L.wp_seq (hB.zext w v r) fun _ => L.wp_seq (hB.bin op hn v _ _) fun _ =>
      L.wp_mono (hB.eqN v _ _) fun _ h5 h4 h3 h2 h1 => by rw [h5, h4, hop, h1, h2, h3]
  · simp only [↓reduceIte]
    exact L.wp_seq (hB.sext w v x) fun _ => L.wp_seq (hB.sext w v y) fun _ =>
      L.wp_seq (hB.sext w v r) fun _ => L.wp_seq (hB.bin op hn v _ _) fun _ =>
      L.wp_mono (hB.eqN v _ _) fun _ h5 h4 h3 h2 h1 => by rw [h5, h4, hop, h1, h2, h3]

theorem noOvfCond_add_sound (hB : B.Sound L V) (signed : Bool) {w : Nat} (hw : 0 < w) (x y r : Arg)
    (hr : r.val V w = x.val V w + y.val V w) :
    L.Wp (noOvfCond B signed .add w (w + 1) x y r) fun c =>
      (c.val V 1).getLsbD 0 =
        !(if signed then (x.val V w).saddOverflow (y.val V w)
          else (x.val V w).uaddOverflow (y.val V w)) :=
  L.wp_mono (noOvfCond_sound hB signed .add (by decide) w (w + 1) x y r (· + ·) fun _ _ => rfl)
    fun _ hc => by rw [hc, hr]; cases signed <;> simp [noOvf_sadd_iff hw, noOvf_uadd_iff]

theorem noOvfCond_sub_sound (hB : B.Sound L V) (signed : Bool) {w : Nat} (hw : 0 < w) (x y r : Arg)
    (hr : r.val V w = x.val V w - y.val V w) :
    L.Wp (noOvfCond B signed .sub w (w + 1) x y r) fun c =>
      (c.val V 1).getLsbD 0 =
        !(if signed then (x.val V w).ssubOverflow (y.val V w)
          else (x.val V w).usubOverflow (y.val V w)) :=
  L.wp_mono (noOvfCond_sound hB signed .sub (by decide) w (w + 1) x y r (· - ·) fun _ _ => rfl)
    fun _ hc => by rw [hc, hr]; cases signed <;> simp [noOvf_ssub_iff hw, noOvf_usub_iff]

theorem noOvfCond_mul_sound (hB : B.Sound L V) (signed : Bool) {w : Nat} (hw : 0 < w) (x y r : Arg)
    (hr : r.val V w = x.val V w * y.val V w) :
    L.Wp (noOvfCond B signed .mul w (2 * w) x y r) fun c =>
      (c.val V 1).getLsbD 0 =
        !(if signed then (x.val V w).smulOverflow (y.val V w)
          else (x.val V w).umulOverflow (y.val V w)) :=
  L.wp_mono (noOvfCond_sound hB signed .mul (by decide) w (2 * w) x y r (· * ·) fun _ _ => rfl)
    fun _ hc => by rw [hc, hr]; cases signed <;> simp [noOvf_smul_iff hw, noOvf_umul_iff]

theorem shiftInRangeCond_sound (hB : B.Sound L V) (w : Nat) (y : Arg) :
    L.Wp (shiftInRangeCond B w y) fun c =>
      (c.val V 1).getLsbD 0 = decide ((y.val V w).toNat < w) :=
  L.wp_mono (hB.cmp .ult (by decide) w y (.imm w)) fun _ hc => by
    rw [hc]; simp only [Node.sem, BitVec.setWidth_eq, Symb.ProofUtil.bv_getLsbD_ofBool_zero,
      BitVec.ult, show (Arg.imm w).val V w = BitVec.ofNat w w from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt Nat.lt_two_pow_self]

theorem shlOvfCond_sound (hB : B.Sound L V) (signed : Bool) (w : Nat) (x y r : Arg) :
    L.Wp (shlOvfCond B signed w x y r) fun c =>
      (c.val V 1).getLsbD 0 =
        ((if signed then (r.val V w).sshiftRight (y.val V w).toNat
          else r.val V w >>> y.val V w) == x.val V w) := by
  unfold shlOvfCond
  have hn : (if signed then Symb.Op.ashr else .lshr) ≠ .var := by cases signed <;> decide
  exact L.wp_seq (hB.bin _ hn w r y) fun _ => L.wp_mono (hB.eqN w _ x) fun _ h2 h1 => by
    rw [h2, h1]; cases signed <;> simp [Node.sem, BitVec.sshiftRight']

theorem shrExactCond_sound (hB : B.Sound L V) (w : Nat) (x y r : Arg) :
    L.Wp (shrExactCond B w x y r) fun c =>
      (c.val V 1).getLsbD 0 = ((r.val V w <<< y.val V w) == x.val V w) :=
  L.wp_seq (hB.bin .shl (by decide) w r y) fun _ => L.wp_mono (hB.eqN w _ x) fun _ h2 h1 => by
    rw [h2, h1]; rfl

theorem divZeroCond_sound (hB : B.Sound L V) (w : Nat) (y : Arg) :
    L.Wp (divZeroCond B w y) fun c =>
      (c.val V 1).getLsbD 0 = (y.val V w == 0#w) :=
  L.wp_mono (hB.eqN w y (.imm 0)) fun _ h => h

theorem sdivOvfCond_sound (hB : B.Sound L V) (w : Nat) (x y : Arg) :
    L.Wp (sdivOvfCond B w x y) fun c =>
      (c.val V 1).getLsbD 0 =
        ((x.val V w == BitVec.intMin w) && (y.val V w == BitVec.allOnes w)) :=
  L.wp_seq (hB.eqN w x (intMinArg w)) fun _ => L.wp_seq (hB.eqN w y (onesArg w)) fun _ =>
    L.wp_mono (hB.and1 _ _) fun _ h3 h2 h1 => by
      rw [h3, h1, h2, intMinArg_val, onesArg_val]

theorem divExactCond_sound (hB : B.Sound L V) (signed : Bool) (w : Nat) (x y : Arg) :
    L.Wp (divExactCond B signed w x y) fun c =>
      (c.val V 1).getLsbD 0 =
        ((if signed then (x.val V w).srem (y.val V w) else x.val V w % y.val V w) == 0#w) := by
  unfold divExactCond
  have hn : (if signed then Symb.Op.srem else .urem) ≠ .var := by cases signed <;> decide
  exact L.wp_seq (hB.bin _ hn w x y) fun _ => L.wp_mono (hB.eqN w _ (.imm 0)) fun _ h2 h1 => by
    rw [h2, h1]; cases signed <;> rfl

theorem oob66Cond_sound (hB : B.Sound L V) (baseOff : Int) (off : Arg) (n sz : Nat) {m : M Arg}
    (hm : oob66Cond B baseOff off n sz = some m) :
    L.Wp m fun c =>
      (c.val V 1).getLsbD 0 =
        (decide (baseOff + (off.val V 64).toInt < 0) ||
         decide ((n : Int) < baseOff + (off.val V 64).toInt + sz)) := by
  unfold oob66Cond at hm; split at hm
  · rename_i hbd; obtain ⟨hlo, hhi, hn, hsz⟩ := hbd; cases hm
    refine L.wp_seq (hB.sext 64 66 off) fun off66 =>
      L.wp_seq (hB.bin .add (by decide) 66 (.imm (BitVec.ofInt 66 baseOff).toNat) off66) fun pos =>
      L.wp_seq (hB.bin .add (by decide) 66 pos (.imm sz)) fun posEnd =>
      L.wp_seq (hB.cmp .slt (by decide) 66 pos (.imm 0)) fun neg =>
      L.wp_seq (hB.cmp .slt (by decide) 66 (.imm n) posEnd) fun hi =>
      L.wp_mono (hB.or1 neg hi) fun _ h6 h5 h4 h3 h2 h1 => ?_
    rw [h6, h4, h5]
    simp only [Node.sem, BitVec.setWidth_eq, Symb.ProofUtil.bv_getLsbD_ofBool_zero]
    let X := off.val V 64
    have hX := toInt_bounds X
    have hse : ((off.val V 64).signExtend 66).toInt = X.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hnat : ∀ k : Nat, k < 2 ^ 65 → (BitVec.ofNat 66 k).toInt = (k : Int) := fun k hk => by
      rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    have hbi : (BitVec.ofNat 66 (BitVec.ofInt 66 baseOff).toNat).toInt = baseOff := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hpos : (pos.val V 66).toInt = baseOff + X.toInt := by
      rw [h2]; simp only [Node.sem, h1, show (Arg.imm (BitVec.ofInt 66 baseOff).toNat).val V 66 =
        BitVec.ofNat 66 (BitVec.ofInt 66 baseOff).toNat from rfl, BitVec.toInt_add, hbi, hse]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hposEnd : (posEnd.val V 66).toInt = baseOff + X.toInt + sz := by
      rw [h3]; simp only [Node.sem, show (Arg.imm sz).val V 66 = BitVec.ofNat 66 sz from rfl,
        BitVec.toInt_add, hpos, hnat sz (by omega)]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    simp only [BitVec.slt, show (Arg.imm 0).val V 66 = BitVec.ofNat 66 0 from rfl,
      show (Arg.imm n).val V 66 = BitVec.ofNat 66 n from rfl,
      hpos, hposEnd, hnat 0 (by omega), hnat n (by omega)]; rfl
  · cases hm

theorem icmpCore_sound (hB : B.Sound L V) (pr : ICmp) (w : Nat) (x y : Arg) :
    L.Wp (icmpCore B pr w x y) fun r =>
      r.val V 1 = BitVec.ofBool (Sem.IntSpec.icmp pr (x.val V w) (y.val V w)) := by
  rw [← AIRLean.IR.Lower.canonICmp_intSpec_eq pr (x.val V w) (y.val V w)]
  unfold icmpCore; cases pr <;> simp only [AIRLean.IR.Lower.canonICmpPair]
  case eq => exact L.wp_mono (hB.eqN w x y) fun _ h => bv1_of_lsb h
  case ne =>
    exact L.wp_seq (hB.eqN w x y) fun _ => L.wp_mono (hB.not1 _) fun _ h2 h1 =>
      bv1_of_lsb (by rw [h2, h1]; rfl)
  all_goals exact L.wp_mono (hB.cmp _ (by decide) w _ _) fun _ h => (by
    rw [h]; simp only [Node.sem, BitVec.setWidth_eq, Sem.IntSpec.icmp])

theorem icastCore_sound (hB : B.Sound L V) {op : CastOp} {w v : Nat} {x : Arg} {m : M Arg}
    (hm : icastCore B op w v x = some m) :
    match op with
    | .zext  => 0 < w ∧ w < v ∧ v ≤ 64 ∧ L.Wp m fun r => r.val V v = (x.val V w).setWidth v
    | .sext  => 0 < w ∧ w < v ∧ v ≤ 64 ∧ L.Wp m fun r => r.val V v = (x.val V w).signExtend v
    | .trunc => 0 < v ∧ v < w ∧ w ≤ 64 ∧ L.Wp m fun r => r.val V v = (x.val V w).setWidth v
    | _      => False := by
  cases op <;> simp only [icastCore] at hm
  case zext =>
    split at hm
    · rename_i hw; cases hm; exact ⟨hw.1, hw.2.1, hw.2.2, hB.zext w v x⟩
    · cases hm
  case sext =>
    split at hm
    · rename_i hw; cases hm; exact ⟨hw.1, hw.2.1, hw.2.2, hB.sext w v x⟩
    · cases hm
  case trunc =>
    split at hm
    · rename_i hw; cases hm
      exact ⟨hw.1, hw.2.1, hw.2.2, L.wp_mono (hB.extract w 0 v x) fun _ h => by
        rw [h]; exact BitVec.eq_of_toNat_eq (by simp)⟩
    · cases hm
  all_goals cases hm

/-! ## 4. Unified Policy-Parameterized `intBinCore` Soundness -/

/-- Soundness contract for an `IntBinPolicy M R` with respect to `L`, `V`, and result relation
`ResOK`. Satisfied by both `SymEval` (branching on the guide bit, assuming guards or producing
poison/div-hits) and `Prove` (recording obligations via `oblige`). -/
structure IntBinPolicy.Sound {M : Type → Type} [Monad M] {R : Type}
    (L : BvLogic M) (V : Nat → PBV) (P : IntBinPolicy M R)
    (ResOK : {w : Nat} → Sem.R (Sem.PoisonOr (BitVec w)) → R → Prop) : Prop where
  retVal : ∀ {w : Nat} {a : Arg} {res : BitVec w},
    a.val V w = res → L.Wp (P.retVal w a) (ResOK (.ok (.value res)))
  guardSafe : ∀ {w : Nat} {why : String} {c : Arg} {okB : Bool} {k : M R}
      {cf : Sem.R (Sem.PoisonOr (BitVec w))},
    (c.val V 1).getLsbD 0 = okB →
    (okB = false → cf = .ok .poison) →
    L.Wp k (fun r => okB = true → ResOK cf r) →
    L.Wp (P.guardSafe w why c k) (ResOK cf)
  guardSafe2 : ∀ {w : Nat} {w1 w2 : String} {c1 c2 : Arg} {ok1 ok2 : Bool} {k : M R}
      {cf : Sem.R (Sem.PoisonOr (BitVec w))},
    (c1.val V 1).getLsbD 0 = ok1 →
    (c2.val V 1).getLsbD 0 = ok2 →
    ((ok1 && ok2) = false → cf = .ok .poison) →
    L.Wp k (fun r => ok1 = true → ok2 = true → ResOK cf r) →
    L.Wp (P.guardSafe2 w w1 w2 c1 c2 k) (ResOK cf)
  guardDivFault : ∀ {w : Nat} {x y : Arg} {signed : Bool} {k : M R}
      {cf : Sem.R (Sem.PoisonOr (BitVec w))},
    0 < w →
    (y.val V w = 0#w → cf = .error .divByZero) →
    (signed = true → x.val V w = BitVec.intMin w → y.val V w = BitVec.allOnes w →
      cf = .error .divOverflow) →
    L.Wp k (fun r => y.val V w ≠ 0#w →
      (signed = true → ¬(x.val V w = BitVec.intMin w ∧ y.val V w = BitVec.allOnes w)) →
      ResOK cf r) →
    L.Wp (P.guardDivFault w x y signed k) (ResOK cf)
  unsup : ∀ {w : Nat} {msg : String} {cf : Sem.R (Sem.PoisonOr (BitVec w))},
    L.Wp (P.unsup msg) (ResOK cf)

private theorem intFlags_contains (fl : Flags) :
    (Concrete.intFlags fl).nsw = fl.contains "nsw" ∧
    (Concrete.intFlags fl).nuw = fl.contains "nuw" ∧
    (Concrete.intFlags fl).exact = fl.contains "exact" := by
  cases fl <;> exact ⟨rfl, rfl, rfl⟩

/-- Continuation-style helper for `add`/`sub`/`mul`/`shl` `nsw`/`nuw` flag dispatch inside
`intBinCore_sound`. -/
private theorem wp_ovfFlags_seq {R : Type} {P : IntBinPolicy M R}
    {ResOK : {w : Nat} → Sem.R (Sem.PoisonOr (BitVec w)) → R → Prop}
    (hP : P.Sound L V ResOK) {w : Nat} {r : Arg} {res : BitVec w}
    (hr : r.val V w = res) (nsw nuw ovS ovU : Bool) (w1 w2 : String)
    (mkS mkU : M Arg)
    (hS : L.Wp mkS fun c => (c.val V 1).getLsbD 0 = !ovS)
    (hU : L.Wp mkU fun c => (c.val V 1).getLsbD 0 = !ovU) :
    L.Wp (match nsw, nuw with
      | true, true => do let s ← mkS; let u ← mkU; P.guardSafe2 w w1 w2 s u (P.retVal w r)
      | true, false => do let s ← mkS; P.guardSafe w w1 s (P.retVal w r)
      | false, true => do let u ← mkU; P.guardSafe w w2 u (P.retVal w r)
      | false, false => P.retVal w r)
      (ResOK (.ok (if nsw && ovS || nuw && ovU then .poison else .value res))) := by
  cases nsw <;> cases nuw
  · simpa using hP.retVal hr
  · refine L.wp_seq hU fun u => ?_
    exact L.wp_mono (hP.guardSafe (okB := (u.val V 1).getLsbD 0) (c := u) (k := P.retVal w r)
      (cf := .ok (if !(u.val V 1).getLsbD 0 then .poison else .value res)) rfl
      (fun h => by rw [h]; rfl)
      (L.wp_mono (hP.retVal hr) fun _ hret hok => by rw [hok]; exact hret))
      fun _ hres hu => by rw [hu, Bool.not_not] at hres; simpa using hres
  · refine L.wp_seq hS fun s => ?_
    exact L.wp_mono (hP.guardSafe (okB := (s.val V 1).getLsbD 0) (c := s) (k := P.retVal w r)
      (cf := .ok (if !(s.val V 1).getLsbD 0 then .poison else .value res)) rfl
      (fun h => by rw [h]; rfl)
      (L.wp_mono (hP.retVal hr) fun _ hret hok => by rw [hok]; exact hret))
      fun _ hres hs => by rw [hs, Bool.not_not] at hres; simpa using hres
  · refine L.wp_seq hS fun s => L.wp_seq hU fun u => ?_
    exact L.wp_mono (hP.guardSafe2 (ok1 := (s.val V 1).getLsbD 0) (ok2 := (u.val V 1).getLsbD 0)
      (c1 := s) (c2 := u) (k := P.retVal w r)
      (cf := .ok (if !((s.val V 1).getLsbD 0 && (u.val V 1).getLsbD 0) then .poison else .value res))
      rfl rfl (fun h => by rw [h]; rfl)
      (L.wp_mono (hP.retVal hr) fun _ hret h1 h2 => by rw [h1, h2]; exact hret))
      fun _ hres hu hs => by rw [hs, hu] at hres; cases ovS <;> cases ovU <;> simpa using hres

/-- Shared helper for `udiv`/`sdiv` exact/non-exact body inside `guardDivFault`. -/
private theorem wp_divBody (hB : B.Sound L V) {R : Type} {P : IntBinPolicy M R}
    {ResOK : {w : Nat} → Sem.R (Sem.PoisonOr (BitVec w)) → R → Prop}
    (hP : P.Sound L V ResOK) (signed exact : Bool) (sop : Symb.Op) (hn : sop ≠ .var)
    {w : Nat} (x y : Arg) (why : String)
    (Q : BitVec w) (hsem : ({ op := sop, w, a := x, b := y } : Node).sem 0 (fun _ => 0) V = Q) :
    L.Wp (if exact = true then do
        let ex ← divExactCond B signed w x y
        P.guardSafe w why ex do P.retVal w (← B.bin sop w x y)
      else do P.retVal w (← B.bin sop w x y))
      (ResOK (.ok (if exact && ((if signed then (x.val V w).srem (y.val V w) else x.val V w % y.val V w) != 0#w)
                   then .poison else .value Q))) := by
  cases exact
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact L.wp_seq (hB.bin sop hn w x y) fun r =>
      L.wp_mono (hP.retVal (res := r.val V w) rfl) fun _ hres hr => by
        rw [hr, hsem] at hres; exact hres
  · simp only [↓reduceIte, Bool.true_and]
    refine L.wp_seq (divExactCond_sound hB signed w x y) fun ex =>
      L.wp_mono (hP.guardSafe (okB := (ex.val V 1).getLsbD 0) (c := ex)
        (cf := .ok (if !(ex.val V 1).getLsbD 0 then .poison else .value Q))
        rfl (fun h => by rw [h]; rfl)
        (L.wp_seq (hB.bin sop hn w x y) fun r =>
          L.wp_mono (hP.retVal (res := r.val V w) rfl) fun _ hret hr hok => by
            rw [hok]; rw [hr, hsem] at hret; exact hret))
        fun _ hres hexv => by rw [hexv] at hres; simpa [bne] using hres

/-- **Unified soundness theorem for `intBinCore`**: proves bit-exact agreement with
`Sem.Int.V.binSpec` across all 13 integer operations and all `nsw`/`nuw`/`exact` flags for any
sound `BvOps` + `IntBinPolicy` pair. -/
theorem intBinCore_sound (hB : B.Sound L V) {R : Type} {P : IntBinPolicy M R}
    {ResOK : {w : Nat} → Sem.R (Sem.PoisonOr (BitVec w)) → R → Prop}
    (hP : P.Sound L V ResOK) (op : BinOp) (fl : Flags) {w : Nat} (hw : 0 < w) (x y : Arg) :
    L.Wp (intBinCore B P op fl w x y)
      (ResOK (binSpec op (Concrete.intFlags fl) (.value (x.val V w)) (.value (y.val V w)))) := by
  obtain ⟨hnsw, hnuw, hexact⟩ := intFlags_contains fl
  let X := x.val V w; let Y := y.val V w
  have hArith : ∀ (sop : Symb.Op) (hn : sop ≠ .var) (w' : Nat) (r : Arg)
      (fB : BitVec w → BitVec w → BitVec w) (fW : BitVec w' → BitVec w' → BitVec w')
      (ovS ovU : Bool),
      (∀ a b, ({ op := sop, w := w', a, b } : Node).sem 0 (fun _ => 0) V = fW (a.val V w') (b.val V w')) →
      (fW (X.signExtend w') (Y.signExtend w') == (fB X Y).signExtend w') = !ovS →
      (fW (X.setWidth w') (Y.setWidth w') == (fB X Y).setWidth w') = !ovU →
      L.Wp (match fl.contains "nsw", fl.contains "nuw" with
        | true, true => do
          let s ← noOvfCond B true sop w w' x y r
          let u ← noOvfCond B false sop w w' x y r
          P.guardSafe2 w "signed overflow (nsw)" "unsigned overflow (nuw)" s u (P.retVal w r)
        | true, false => do
          let s ← noOvfCond B true sop w w' x y r
          P.guardSafe w "signed overflow (nsw)" s (P.retVal w r)
        | false, true => do
          let u ← noOvfCond B false sop w w' x y r
          P.guardSafe w "unsigned overflow (nuw)" u (P.retVal w r)
        | false, false => P.retVal w r)
        fun res => r.val V w = fB X Y →
          ResOK (.ok (if fl.contains "nsw" && ovS || fl.contains "nuw" && ovU then .poison else .value (fB X Y))) res :=
    fun sop hn w' r fB fW ovS ovU hopW hsW huW =>
      L.wp_mono (wp_ovfFlags_seq hP (r := r) (res := r.val V w) rfl
        (fl.contains "nsw") (fl.contains "nuw")
        (!(fW (X.signExtend w') (Y.signExtend w') == (r.val V w).signExtend w'))
        (!(fW (X.setWidth w') (Y.setWidth w') == (r.val V w).setWidth w'))
        _ _ _ _
        (L.wp_mono (noOvfCond_sound hB true sop hn w w' x y r fW hopW) fun _ h => by simpa using h)
        (L.wp_mono (noOvfCond_sound hB false sop hn w w' x y r fW hopW) fun _ h => by simpa using h))
        fun _ hres hr => by rw [hr, hsW, huW, Bool.not_not, Bool.not_not] at hres; exact hres
  unfold intBinCore
  cases op with
  | add =>
    dsimp only; rw [show (BinOp.add == .mul) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine L.wp_seq (hB.bin .add (by decide) w x y) fun r =>
      L.wp_mono (hArith .add (by decide) (w + 1) r (· + ·) (· + ·) _ _ (fun _ _ => rfl)
        (noOvf_sadd_iff hw X Y) (noOvf_uadd_iff X Y)) fun _ h hr => ?_
    simpa [binSpec, IntSpec.lift2, IntSpec.add, hnsw, hnuw, X, Y, pure, Except.pure] using h hr
  | sub =>
    dsimp only; rw [show (BinOp.sub == .mul) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine L.wp_seq (hB.bin .sub (by decide) w x y) fun r =>
      L.wp_mono (hArith .sub (by decide) (w + 1) r (· - ·) (· - ·) _ _ (fun _ _ => rfl)
        (noOvf_ssub_iff hw X Y) (noOvf_usub_iff X Y)) fun _ h hr => ?_
    simpa [binSpec, IntSpec.lift2, IntSpec.sub, hnsw, hnuw, X, Y, pure, Except.pure] using h hr
  | mul =>
    dsimp only; rw [show (BinOp.mul == .mul) = true from rfl]; simp only [↓reduceIte]
    refine L.wp_seq (hB.bin .mul (by decide) w x y) fun r =>
      L.wp_mono (hArith .mul (by decide) (2 * w) r (· * ·) (· * ·) _ _ (fun _ _ => rfl)
        (noOvf_smul_iff hw X Y) (noOvf_umul_iff X Y)) fun _ h hr => ?_
    simpa [binSpec, IntSpec.lift2, IntSpec.mul, hnsw, hnuw, X, Y, pure, Except.pure] using h hr
  | and | or | xor =>
    refine L.wp_seq (hB.bin _ (by decide) w x y) fun r =>
      L.wp_mono (hP.retVal (res := r.val V w) rfl) fun _ hres hr => by
        rw [hr] at hres
        simpa [binSpec, IntSpec.lift2, IntSpec.and, IntSpec.or, IntSpec.xor, Node.sem, pure, Except.pure] using hres
  | shl =>
    refine L.wp_seq (shiftInRangeCond_sound hB w y) fun inR => ?_
    refine L.wp_mono (hP.guardSafe (okB := (inR.val V 1).getLsbD 0) (c := inR)
      (cf := .ok (if !(inR.val V 1).getLsbD 0 then .poison
        else if fl.contains "nsw" && ((X <<< Y).sshiftRight Y.toNat != X) ||
                fl.contains "nuw" && ((X <<< Y) >>> Y != X)
             then .poison else .value (X <<< Y)))
      rfl (fun h => by rw [h]; rfl)
      (L.wp_seq (hB.bin .shl (by decide) w x y) fun r =>
        L.wp_mono (wp_ovfFlags_seq hP (r := r) (res := r.val V w) rfl
          (fl.contains "nsw") (fl.contains "nuw")
          (!((r.val V w).sshiftRight Y.toNat == X))
          (!((r.val V w >>> Y) == X))
          _ _ _ _
          (L.wp_mono (shlOvfCond_sound hB true w x y r) fun _ h => by simpa [X, Y] using h)
          (L.wp_mono (shlOvfCond_sound hB false w x y r) fun _ h => by simpa [X, Y] using h))
          fun _ hres hr hok => by
            have hr' : r.val V w = X <<< Y := hr
            rw [hok]; rw [hr'] at hres; simpa [bne] using hres))
      fun _ hres hinR => ?_
    rw [hinR] at hres
    by_cases hlt : Y.toNat < w
    · simpa [binSpec, IntSpec.lift2, IntSpec.shl, hlt, show ¬ w ≤ Y.toNat by omega,
        hnsw, hnuw, X, Y, pure, Except.pure] using hres
    · simpa [binSpec, IntSpec.lift2, IntSpec.shl, hlt, show w ≤ Y.toNat by omega,
        X, Y, pure, Except.pure] using hres
  | lshr | ashr =>
    have hsr : ∀ (sop : Symb.Op) (hn : sop ≠ .var) (F : BitVec w → BitVec w → BitVec w),
        (∀ a b, ({ op := sop, w, a, b } : Node).sem 0 (fun _ => 0) V = F (a.val V w) (b.val V w)) →
        (F X Y <<< Y = (X >>> Y) <<< Y) →
        L.Wp (do
          let inR ← shiftInRangeCond B w y
          P.guardSafe w "shift by the width or more" inR do
            let r ← B.bin sop w x y
            if fl.contains "exact" = true then
              let ex ← shrExactCond B w x y r
              P.guardSafe w "exact shift drops a bit" ex (P.retVal w r)
            else P.retVal w r)
          (ResOK (.ok (if w ≤ Y.toNat then .poison
            else if fl.contains "exact" && (((X >>> Y) <<< Y) != X) then .poison
            else .value (F X Y)))) := fun sop hn F hop hrt =>
      L.wp_seq (shiftInRangeCond_sound hB w y) fun inR =>
      L.wp_mono (hP.guardSafe (okB := (inR.val V 1).getLsbD 0) (c := inR)
        (cf := .ok (if !(inR.val V 1).getLsbD 0 then .poison
          else if fl.contains "exact" && (((X >>> Y) <<< Y) != X) then .poison
          else .value (F X Y)))
        rfl (fun h => by rw [h]; rfl)
        (L.wp_seq (hB.bin sop hn w x y) fun r => by
          cases hex : fl.contains "exact"
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact L.wp_mono (hP.retVal (res := r.val V w) rfl) fun _ hres hr hok => by
              rw [hok]; rw [hr, hop] at hres; simpa [X, Y] using hres
          · simp only [↓reduceIte]
            refine L.wp_seq (shrExactCond_sound hB w x y r) fun ex =>
              L.wp_mono (hP.guardSafe (okB := (ex.val V 1).getLsbD 0) (c := ex) (k := P.retVal w r)
                (cf := .ok (if !(ex.val V 1).getLsbD 0 then .poison else .value (r.val V w)))
                rfl (fun h => by rw [h]; rfl)
                (L.wp_mono (hP.retVal (res := r.val V w) rfl) fun _ hret hok => by rw [hok]; exact hret))
                fun _ hres hexv hr hok => by
                  rw [hok]; rw [hexv, hr, hop] at hres
                  simpa [hrt, bne, X, Y] using hres))
        fun _ hres hinR => by
          rw [hinR] at hres
          by_cases hlt : Y.toNat < w
          · simpa [hlt, show ¬ w ≤ Y.toNat by omega, Y] using hres
          · simpa [hlt, show w ≤ Y.toNat by omega, Y] using hres
    first
    | (rw [show (BinOp.lshr == .lshr) = true from rfl]; simp only [↓reduceIte]
       simpa [binSpec, IntSpec.lift2, IntSpec.lshr, hexact, X, Y, pure, Except.pure] using
         hsr .lshr (by decide) (· >>> ·) (fun _ _ => rfl) rfl)
    | (rw [show (BinOp.ashr == .lshr) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
       simpa [binSpec, IntSpec.lift2, IntSpec.ashr, hexact, X, Y, pure, Except.pure] using
         hsr .ashr (by decide) (fun a b => a.sshiftRight b.toNat)
           (fun _ _ => by simp [Node.sem, BitVec.sshiftRight'])
           (by simpa [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq'] using sshiftRight_shiftLeft X Y.toNat))
  | udiv =>
    refine hP.guardDivFault hw (fun hz => by simp [binSpec, IntSpec.liftDiv, hz]; rfl)
      (fun hs => by cases hs) ?_
    simp only [Bool.true_and, show (BinOp.udiv == .sdiv || BinOp.udiv == .srem) = false from rfl]
    exact L.wp_mono (wp_divBody hB hP false (fl.contains "exact") .udiv (by decide) x y _ (X.smtUDiv Y) rfl)
      fun _ hres hnz _ => by
        rw [smtUDiv_eq_udiv _ _ hnz] at hres
        simpa [binSpec, IntSpec.liftDiv, IntSpec.udiv, hnz, hexact, X, Y, pure, Except.pure] using hres
  | urem =>
    refine hP.guardDivFault hw (fun hz => by simp [binSpec, IntSpec.liftDiv, hz]; rfl)
      (fun hs => by cases hs) ?_
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact L.wp_seq (hB.bin .urem (by decide) w x y) fun r =>
      L.wp_mono (hP.retVal (res := r.val V w) rfl) fun _ hres hr hnz _ => by
        rw [hr] at hres
        simpa [binSpec, IntSpec.liftDiv, IntSpec.urem, hnz, Node.sem, pure, Except.pure] using hres
  | sdiv =>
    refine hP.guardDivFault hw (fun hz => by simp [binSpec, IntSpec.liftDiv, hz]; rfl)
      (fun _ hx hy => by simp [binSpec, IntSpec.liftDiv, IntSpec.sdiv, hx, hy, Nat.pos_iff_ne_zero.mp hw]; rfl) ?_
    simp only [Bool.true_and, show (BinOp.sdiv == .sdiv || BinOp.sdiv == .srem) = true from rfl]
    exact L.wp_mono (wp_divBody hB hP true (fl.contains "exact") .sdiv (by decide) x y _ (X.smtSDiv Y) rfl)
      fun _ hres hnz hnov => by
        have hnov' := hnov trivial
        rw [smtSDiv_eq_sdiv _ _ hnz] at hres
        simpa [binSpec, IntSpec.liftDiv, IntSpec.sdiv, hnz, hnov', hexact, X, Y, pure, Except.pure] using hres
  | srem =>
    refine hP.guardDivFault hw (fun hz => by simp [binSpec, IntSpec.liftDiv, hz]; rfl)
      (fun _ hx hy => by simp [binSpec, IntSpec.liftDiv, IntSpec.srem, hx, hy, Nat.pos_iff_ne_zero.mp hw]; rfl) ?_
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact L.wp_seq (hB.bin .srem (by decide) w x y) fun r =>
      L.wp_mono (hP.retVal (res := r.val V w) rfl) fun _ hres hr hnz hnov => by
        have hnov' := hnov rfl
        rw [hr] at hres
        simpa [binSpec, IntSpec.liftDiv, IntSpec.srem, hnz, hnov', Node.sem, pure, Except.pure] using hres
  | fadd | fsub | fmul | fdiv | frem => exact hP.unsup

end BuilderProofs

end AIRLean.IR.CoreExec
