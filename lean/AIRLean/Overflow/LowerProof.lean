import AIRLean.Overflow.Lower
import AIRLean.Overflow.Check
import AIRLean.Sem.IntSpec

/-!
# The lowering of integer binary instructions is correct

`Overflow.Lower` (AIR AST to the register model `Prog` of `Overflow.Model`) is otherwise tested
via `CmdTest.NativeSuite` and `tests/test_contracts.py`. This file proves its integer binary
instructions,
`binInt` with `ring`, `anch`, `normK`, `sextO`, `zextO` and `freshData`, against the LLVM
semantics of `Sem.IntSpec`.

The relation: operand `o` represents the IR's `w`-bit value `v` (`Rep`) when its `ir` is `v`
modulo `2^w`. A lowering step `m` meets `Spec m st P Q` when every successful run from the
lowering state `st` appends instructions to the current block (`Emits`) that, from any
registers satisfying `P`, run for some choice of havoc values (`Execs`) to registers satisfying
`Q` of the result, writing only registers the step allocated (`Frame`).

* `binInt_spec`: if the IR instruction (`irBin`, any flags) gives a defined value `v`, the
  result operand represents `v` whenever the operands represent the IR operands. Poison
  results (`nsw`/`nuw`/`exact`, over-wide shifts) and undefined behaviour (division by zero,
  `sdiv` overflow) are excluded; the model's value for them is a refinement.
* `ring_nsw`, `ring_nuw`: across `add`/`sub`/`mul nsw` (`nuw`) with a defined result, the exact
  value `ex` stays the IR's signed (unsigned) value.
* `Execs.reach`: instructions placed in a block of a `Prog` run under `Prog.step`, so a state
  reached before them reaches the state after them (`Reach`).

So at an integer binary instruction every IR execution has a model execution with the same
values: a verdict about all model executions (`overflowcheck`'s clean, `acc_exact`) is about the
IR there. Three hypotheses of `binInt_spec` are about other lowering code: `trailingZeros` for
`or x, C` lowered as `add`; the operand lowering `val` (`value`/`remat`) for the `(x << c) >> c`
pattern (`ValRep`); and `Env.defs` holding the SSA definition of the shifted value (`ShlDef`).

The other constructs of `Lower` are proved in `Overflow/LowerSpec.lean`; what stays tested only
is listed there.
-/

namespace AIRLean.Overflow
open AIRLean.IR AIRLean.Sem

/-! ### Running emitted instructions -/

/-- `is` runs from `s` to `s'` for some choice of havoc values. -/
inductive Execs : Regs → List Ins → Regs → Prop
  | nil {s : Regs} : Execs s [] s
  | cons {s s1 s2 : Regs} {h : Int} {i : Ins} {is : List Ins} :
      execIns s h i = some s1 → Execs s1 is s2 → Execs s (i :: is) s2

theorem Execs.append {s s1 s2 : Regs} {is js : List Ins} (h1 : Execs s is s1)
    (h2 : Execs s1 js s2) : Execs s (is ++ js) s2 := by
  induction h1 with
  | nil => exact h2
  | cons he _ ih => exact .cons he (ih h2)

/-- Registers below `n` are unchanged. -/
def Frame (n : Nat) (s s' : Regs) : Prop := s'.size = s.size ∧ ∀ i < n, s'.get i = s.get i

theorem Frame.trans {n m : Nat} {s s1 s2 : Regs} (hnm : n ≤ m) (h1 : Frame n s s1)
    (h2 : Frame m s1 s2) : Frame n s s2 :=
  ⟨h2.1.trans h1.1, fun i hi => (h2.2 i (by omega)).trans (h1.2 i hi)⟩

theorem Frame.refl (n : Nat) (s : Regs) : Frame n s s := ⟨rfl, fun _ _ => rfl⟩

/-- Writing register `d ≥ n` keeps the frame below `n`. -/
theorem Frame.put {n d : Nat} (s : Regs) (v : Int × Int) (hd : n ≤ d) : Frame n s (s.put d v) :=
  ⟨Regs.size_put _ _ _, fun i hi => by rw [Regs.get_put]; split <;> first | omega | rfl⟩

def Opnd.Below (n : Nat) : Opnd → Prop
  | .r i => i < n
  | .k _ => True

theorem Opnd.Below.mono {n m : Nat} {a : Opnd} (h : a.Below n) (hm : n ≤ m) : a.Below m := by
  cases a <;> simp_all [Opnd.Below]; omega

theorem Frame.ir {n : Nat} {s s' : Regs} (hf : Frame n s s') {a : Opnd} (ha : a.Below n) :
    a.ir s' = a.ir s := by
  cases a with
  | r i => simp only [Opnd.ir]; rw [hf.2 i ha]
  | k v => rfl

theorem Frame.ex {n : Nat} {s s' : Regs} (hf : Frame n s s') {a : Opnd} (ha : a.Below n) :
    a.ex s' = a.ex s := by
  cases a with
  | r i => simp only [Opnd.ex]; rw [hf.2 i ha]
  | k v => rfl

theorem put_get_same {s : Regs} {d : Nat} {v : Int × Int} (hd : d < s.size) :
    (s.put d v).get d = v := by
  rw [Regs.get_put]; simp [hd]

/-- Instructions at `pc` of block `b` of a program run as `Execs` says: a state reached before
them reaches the state after them. -/
theorem Execs.reach {p : Prog} {b : Nat} {s s' : Regs} {is : List Ins} (hx : Execs s is s') :
    ∀ {pc : Nat}, (∀ k (hk : k < is.length), (p.insOf b)[pc + k]? = some is[k]) →
      Reach p ⟨b, pc, s⟩ → Reach p ⟨b, pc + is.length, s'⟩ := by
  induction hx with
  | nil => intro pc _ hr; simpa using hr
  | @cons s s1 s2 h i is he _ ih =>
    intro pc hb hr
    have h0 := hb 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hst : p.step ⟨b, pc, s⟩ h 0 = some ⟨b, pc + 1, s1⟩ := by
      unfold Prog.insOf at h0
      unfold Prog.step
      cases hbl : p.blocks[b]? with
      | none => simp [hbl] at h0
      | some B =>
        simp only [hbl, Option.map_some, Option.getD_some] at h0
        simp [h0, he]
    have := ih (pc := pc + 1) (fun k hk => by
      have := hb (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) (Reach.step hr hst)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-! ### Representatives -/

/-- Operand `o` represents the IR's `w`-bit value `v`: its `ir` is `v` modulo `2^w`. -/
def Rep (w : Nat) (s : Regs) (o : Opnd) (v : BitVec w) : Prop := canonU w (o.ir s) = v.toNat

theorem canonU_nat {w : Nat} (v : BitVec w) : canonU w (v.toNat : Int) = v.toNat :=
  canonU_eq (Int.natCast_nonneg _) (by rw [pw_nat]; exact Int.ofNat_lt.mpr v.isLt)

theorem canonU_canonU (w : Nat) (x : Int) : canonU w (canonU w x) = canonU w x := by
  unfold canonU; exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

theorem canonU_canonS (w : Nat) (x : Int) : canonU w (canonS w x) = canonU w x := by
  unfold canonS canonU
  split
  · exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
  · rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
      Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

/-- `canonS` reads only the low `w` bits. -/
theorem canonS_congr {w : Nat} {x y : Int} (h : canonU w x = canonU w y) :
    canonS w x = canonS w y := by
  unfold canonU at h; unfold canonS; rw [h]

theorem canonS_nat {w : Nat} (v : BitVec w) : canonS w (v.toNat : Int) = v.toInt := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hv := v.isLt
  unfold canonS
  have e : (v.toNat : Int) % pw w = v.toNat := canonU_nat v
  rw [e]
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp [pw]; omega
  · obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
    have hs : pw (u + 1) = 2 * pw u := pw_succ u
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : Nat) ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; omega
    have hp : pw u = ((2 ^ u : Nat) : Int) := pw_nat u
    have hp1 : pw (u + 1) = ((2 ^ (u + 1) : Nat) : Int) := pw_nat (u + 1)
    by_cases hc : 2 * v.toNat < 2 ^ (u + 1)
    · have hc' : (v.toNat : Int) < pw u := by omega
      simp only [hc, hc', ite_true]
    · have hc' : ¬ (v.toNat : Int) < pw u := by omega
      simp only [hc, hc', ite_false, hp1]

theorem canonU_toInt {w : Nat} (v : BitVec w) : canonU w v.toInt = v.toNat := by
  rw [← canonS_nat, canonU_canonS, canonU_nat]

theorem canonU_bmod (w : Nat) (x : Int) : canonU w (x.bmod (2 ^ w)) = canonU w x := by
  unfold canonU pw; exact Int.bmod_emod

theorem canonU_add (w : Nat) (x y : Int) :
    canonU w (x + y) = canonU w (canonU w x + canonU w y) := by
  unfold canonU; exact Int.add_emod _ _ _

theorem canonU_sub (w : Nat) (x y : Int) :
    canonU w (x - y) = canonU w (canonU w x - canonU w y) := by
  unfold canonU; exact Int.sub_emod _ _ _

theorem canonU_mul (w : Nat) (x y : Int) :
    canonU w (x * y) = canonU w (canonU w x * canonU w y) := by
  unfold canonU; exact Int.mul_emod _ _ _

/-! ### The operations that read their operands -/

/-- `v` is the defined (neither poison nor undefined) IR result of the operation `op` on `x`,
`y` (LLVM semantics as in `Sem.IntSpec`, excluding division by zero and signed division
overflow). -/
def AOp.Res {w : Nat} (op : AOp) (x y v : BitVec w) : Prop :=
  match op with
  | .udiv => y ≠ 0 ∧ v = x / y
  | .urem => y ≠ 0 ∧ v = x % y
  | .sdiv => y ≠ 0 ∧ ¬ (x = BitVec.intMin w ∧ y = BitVec.allOnes w) ∧ v = x.sdiv y
  | .srem => y ≠ 0 ∧ ¬ (x = BitVec.intMin w ∧ y = BitVec.allOnes w) ∧ v = x.srem y
  | .lshr => y.toNat < w ∧ v = x >>> y
  | .ashr => y.toNat < w ∧ v = x.sshiftRight y.toNat
  | .shl => y.toNat < w ∧ v = x <<< y
  | .and => v = x &&& y
  | .or => v = x ||| y
  | .xor => v = x ^^^ y
  | .umin => v = IntSpec.umin x y
  | .umax => v = IntSpec.umax x y
  | .smin => v = IntSpec.smin x y
  | .smax => v = IntSpec.smax x y

theorem toNat_ne_zero {w : Nat} {y : BitVec w} (h : y ≠ 0) : (y.toNat : Int) ≠ 0 := by
  intro e; apply h; apply BitVec.eq_of_toNat_eq; simp; omega

theorem toInt_ne_zero {w : Nat} {y : BitVec w} (h : y ≠ 0) : y.toInt ≠ 0 := by
  intro e; apply h; apply BitVec.toInt_inj.mp; rw [e]; simp

theorem not_sdiv_ovf {w : Nat} {x y : BitVec w}
    (h : ¬ (x = BitVec.intMin w ∧ y = BitVec.allOnes w)) :
    ¬ (0 < w ∧ x.toInt = -pw (w - 1) ∧ y.toInt = -1) := by
  rintro ⟨hw, hx, hy⟩
  apply h
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  have hp : pw u = ((2 ^ u : Nat) : Int) := pw_nat u
  have hp1 : pw (u + 1) = ((2 ^ (u + 1) : Nat) : Int) := pw_nat (u + 1)
  have hs : pw (u + 1) = 2 * pw u := pw_succ u
  have hpos : 0 < pw u := pw_pos u
  simp only [Nat.add_sub_cancel] at hx
  have hx_nat : x.toNat = 2 ^ u := by
    have h1 := canonU_toInt x
    rw [hx] at h1
    unfold canonU at h1
    have h2 : (-pw u) % pw (u + 1) = pw u := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [h2, hp] at h1
    omega
  have hy_nat : y.toNat = 2 ^ (u + 1) - 1 := by
    have h1 := canonU_toInt y
    rw [hy] at h1
    unfold canonU at h1
    have h2 : (-1 : Int) % pw (u + 1) = pw (u + 1) - 1 := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [h2, hp1] at h1
    have hpow : 0 < 2 ^ (u + 1) := Nat.two_pow_pos (u + 1)
    omega
  exact ⟨BitVec.eq_of_toNat_eq (by rw [hx_nat, BitVec.toNat_intMin_of_pos hw, Nat.add_sub_cancel]),
         BitVec.eq_of_toNat_eq (by rw [hy_nat, BitVec.toNat_allOnes])⟩

/-- The model's anchored operation computes the IR's result modulo `2^w`, from any
representatives of the operands and whatever value it gives a poison result. -/
theorem aop_rep {w : Nat} {op : AOp} {xv yv v : BitVec w} (hr : op.Res xv yv v) {x y : Int}
    (hx : canonU w x = xv.toNat) (hy : canonU w y = yv.toNat) (h : Int) :
    canonU w (op.f w x y h) = v.toNat := by
  have sx : canonS w x = xv.toInt := by
    rw [canonS_congr (hx.trans (canonU_nat xv).symm), canonS_nat]
  have sy : canonS w y = yv.toInt := by
    rw [canonS_congr (hy.trans (canonU_nat yv).symm), canonS_nat]
  cases op <;> simp only [AOp.Res] at hr <;> simp only [AOp.f, hx, hy, sx, sy]
  case udiv =>
    simp only [toNat_ne_zero hr.1, ite_false]
    rw [hr.2, canonU_canonU, ← Int.natCast_ediv, ← BitVec.toNat_udiv, canonU_nat]
  case urem =>
    simp only [toNat_ne_zero hr.1, ite_false]
    rw [hr.2, canonU_canonU, ← Int.natCast_emod, ← BitVec.toNat_umod, canonU_nat]
  case sdiv =>
    have hcond : ¬ (yv.toInt = 0 ∨ (0 < w ∧ xv.toInt = -pw (w - 1) ∧ yv.toInt = -1)) :=
      not_or.mpr ⟨toInt_ne_zero hr.1, not_sdiv_ovf hr.2.1⟩
    simp only [hcond, ite_false]
    rw [hr.2.2, canonU_canonS, ← canonU_toInt, BitVec.toInt_sdiv, canonU_bmod]
  case srem =>
    have hcond : ¬ (yv.toInt = 0 ∨ (0 < w ∧ xv.toInt = -pw (w - 1) ∧ yv.toInt = -1)) :=
      not_or.mpr ⟨toInt_ne_zero hr.1, not_sdiv_ovf hr.2.1⟩
    simp only [hcond, ite_false]
    rw [hr.2.2, canonU_canonS, ← canonU_toInt, BitVec.toInt_srem]
  case lshr =>
    have hl : (yv.toNat : Int) < w := by have := hr.1; omega
    simp only [hl, ite_true, Int.toNat_natCast]
    rw [hr.2, canonU_canonU, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.natCast_pow]
    exact canonU_eq (Int.ediv_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide)))
      (Int.lt_of_le_of_lt (Int.ediv_le_self _ (Int.natCast_nonneg _))
        (by rw [pw_nat]; exact Int.ofNat_lt.mpr xv.isLt))
  case ashr =>
    have hl : (yv.toNat : Int) < w := by have := hr.1; omega
    simp only [hl, ite_true, Int.toNat_natCast]
    rw [hr.2, canonU_canonS, ← canonU_toInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
      Int.natCast_pow]
    rfl
  case shl =>
    have hl : (yv.toNat : Int) < w := by have := hr.1; omega
    simp only [hl, ite_true, Int.toNat_natCast]
    rw [hr.2, canonU_canonU, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    unfold canonU; rw [pw_nat]; push_cast; rfl
  case and =>
    rw [hr, Int.toNat_natCast, Int.toNat_natCast, canonU_canonU, Int.ofNat_eq_natCast,
      ← BitVec.toNat_and, canonU_nat]
  case or =>
    rw [hr, Int.toNat_natCast, Int.toNat_natCast, canonU_canonU, Int.ofNat_eq_natCast,
      ← BitVec.toNat_or, canonU_nat]
  case xor =>
    rw [hr, Int.toNat_natCast, Int.toNat_natCast, canonU_canonU, Int.ofNat_eq_natCast,
      ← BitVec.toNat_xor, canonU_nat]
  case umin =>
    rw [hr, canonU_canonU]; unfold IntSpec.umin
    split
    · next hc => rw [BitVec.ule_iff_toNat_le] at hc; rw [Int.min_eq_left (by omega), canonU_nat]
    · next hc =>
      rw [BitVec.ule_iff_toNat_le] at hc; rw [Int.min_eq_right (by omega), canonU_nat]
  case umax =>
    rw [hr, canonU_canonU]; unfold IntSpec.umax
    split
    · next hc => rw [BitVec.ule_iff_toNat_le] at hc; rw [Int.max_eq_left (by omega), canonU_nat]
    · next hc =>
      rw [BitVec.ule_iff_toNat_le] at hc; rw [Int.max_eq_right (by omega), canonU_nat]
  case smin =>
    rw [hr, canonU_canonS]; unfold IntSpec.smin
    split
    · next hc =>
      rw [BitVec.sle_iff_toInt_le] at hc; rw [Int.min_eq_left (by omega), canonU_toInt]
    · next hc =>
      rw [BitVec.sle_iff_toInt_le] at hc; rw [Int.min_eq_right (by omega), canonU_toInt]
  case smax =>
    rw [hr, canonU_canonS]; unfold IntSpec.smax
    split
    · next hc =>
      rw [BitVec.sle_iff_toInt_le] at hc; rw [Int.max_eq_left (by omega), canonU_toInt]
    · next hc =>
      rw [BitVec.sle_iff_toInt_le] at hc; rw [Int.max_eq_right (by omega), canonU_toInt]

/-! ### Lowering steps -/

/-- Unfold a run of the lowering's state monad. -/
local macro "simp_lm" " at " h:ident : tactic => `(tactic| simp only [isData, freshData, newReg,
  emit, StateT.run, bind, StateT.bind, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify,
  MonadState.modifyGet, pure, StateT.pure, Except.pure, Except.bind, get, getThe, MonadStateOf.get,
  StateT.get, Except.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at $h:ident)

/-- The instructions of block `c` so far. -/
def blockIns (st : LS) (c : Nat) : List Ins := (st.blocks.getD c #[]).toList

/-- From `st` to `st'` the lowering appended `is` to the current block and only allocated
registers. -/
structure Emits (st st' : LS) (is : List Ins) : Prop where
  cur : st'.cur = st.cur
  size : st'.blocks.size = st.blocks.size
  nregs : st.nregs ≤ st'.nregs
  blk : blockIns st' st.cur = blockIns st st.cur ++ is

theorem Emits.refl (st : LS) : Emits st st [] := ⟨rfl, rfl, Nat.le_refl _, by simp⟩

theorem Emits.trans {st st1 st2 : LS} {is js : List Ins} (h1 : Emits st st1 is)
    (h2 : Emits st1 st2 js) : Emits st st2 (is ++ js) :=
  ⟨h2.cur.trans h1.cur, h2.size.trans h1.size, Nat.le_trans h1.nregs h2.nregs,
   by rw [← h1.cur, h2.blk, h1.cur, h1.blk, List.append_assoc]⟩

/-- A lowering step `m` run from `st`: whenever it succeeds, it appends instructions that,
from any registers satisfying `P` (large enough for every register allocated so far), run to
registers satisfying `Q` of its result, writing only the registers it allocated. -/
def Spec {α : Type} (m : LM α) (st : LS) (P : Regs → Prop) (Q : α → Regs → Prop) : Prop :=
  ∀ o st', m.run st = .ok (o, st') → ∃ is, Emits st st' is ∧
    ∀ s, st'.nregs ≤ s.size → P s → ∃ s', Execs s is s' ∧ Frame st.nregs s s' ∧ Q o s'

theorem Spec.bind {α β : Type} {m : LM α} {f : α → LM β} {st : LS} {P : Regs → Prop}
    {Q : α → Regs → Prop} {R : β → Regs → Prop} (h1 : Spec m st P Q)
    (h2 : ∀ a st1, m.run st = .ok (a, st1) → Spec (f a) st1 (Q a) R) :
    Spec (m >>= f) st P R := by
  intro o st' hr
  rw [StateT.run_bind] at hr
  cases hm : m.run st with
  | error e => rw [hm] at hr; cases hr
  | ok p =>
    obtain ⟨a, st1⟩ := p
    rw [hm] at hr
    obtain ⟨is, he1, hs1⟩ := h1 a st1 hm
    obtain ⟨js, he2, hs2⟩ := h2 a st1 hm o st' hr
    refine ⟨is ++ js, he1.trans he2, fun s hsz hp => ?_⟩
    obtain ⟨s1, x1, f1, q1⟩ := hs1 s (Nat.le_trans he2.nregs hsz) hp
    obtain ⟨s2, x2, f2, q2⟩ := hs2 s1 (by rw [f1.1]; exact hsz) q1
    exact ⟨s2, x1.append x2, f1.trans he1.nregs f2, q2⟩

theorem Spec.imp {α : Type} {m : LM α} {st : LS} {P P' : Regs → Prop}
    {Q Q' : α → Regs → Prop} (h : Spec m st P Q) (hP : ∀ s, P' s → P s)
    (hQ : ∀ o s s', P' s → Frame st.nregs s s' → Q o s' → Q' o s') : Spec m st P' Q' := by
  intro o st' hr
  obtain ⟨is, he, hs⟩ := h o st' hr
  refine ⟨is, he, fun s hsz hp => ?_⟩
  obtain ⟨s', x, f, q⟩ := hs s hsz (hP s hp)
  exact ⟨s', x, f, hQ o s s' hp f q⟩

theorem emits_one {st st' : LS} {i : Ins} (hcur : st.cur < st.blocks.size)
    (hc : st'.cur = st.cur) (hb : st'.blocks = st.blocks.modify st.cur (fun q => q.push i))
    (hn : st.nregs ≤ st'.nregs) : Emits st st' [i] := by
  refine ⟨hc, by rw [hb, Array.size_modify], hn, ?_⟩
  simp [blockIns, hb, Array.getD_eq_getD_getElem?, hcur, Array.getElem_modify]

/-- The state after `newReg` and `emit i` (the register is `st.nregs`). -/
def LS.emitNew (st : LS) (i : Ins) : LS :=
  { st with
    nregs := st.nregs + 1
    blocks := st.blocks.modify st.cur (fun q => q.push i)
    lines := st.lines.modify st.cur (fun q => q.push st.line)
    flags := st.flags.modify st.cur (fun q => q.push st.fl) }

theorem emits_new {st : LS} (hcur : st.cur < st.blocks.size) (i : Ins) :
    Emits st (st.emitNew i) [i] :=
  emits_one hcur rfl rfl (Nat.le_succ _)

/-- Writing a fresh register `d` keeps the operands below `d`. -/
theorem put_fresh {s : Regs} {d : Nat} (v : Int × Int) {a : Opnd} (ha : a.Below d) :
    a.ir (s.put d v) = a.ir s ∧ a.ex (s.put d v) = a.ex s :=
  ⟨(Frame.put s v (Nat.le_refl d)).ir ha, (Frame.put s v (Nat.le_refl d)).ex ha⟩

theorem ring_spec {op : ROp} {a b : Opnd} {st : LS} (hcur : st.cur < st.blocks.size)
    (ha : a.Below st.nregs) (hb : b.Below st.nregs) :
    Spec (ring op a b) st (fun _ => True) fun o s =>
      o.ir s = op.f (a.ir s) (b.ir s) ∧ o.ex s = op.f (a.ex s) (b.ex s) := by
  intro o st' h
  by_cases hk : ∃ x y, a = .k x ∧ b = .k y
  · obtain ⟨x, y, rfl, rfl⟩ := hk
    simp only [ring, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], Emits.refl _, fun s _ _ => ⟨s, .nil, Frame.refl _ _, rfl, rfl⟩⟩
  · have e : (ring op a b).run st =
        .ok (.r st.nregs, st.emitNew (.ring op st.nregs a b)) := by
      cases a <;> cases b <;> first
        | (exfalso; exact hk ⟨_, _, rfl, rfl⟩)
        | rfl
    rw [e] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, emits_new hcur _, fun s hs _ =>
      ⟨_, .cons (h := 0) rfl .nil, Frame.put s _ (Nat.le_refl _), ?_⟩⟩
    have hd : st.nregs < s.size := by simp [LS.emitNew] at hs; omega
    simp only []
    rw [(put_fresh _ ha).1, (put_fresh _ hb).1, (put_fresh _ ha).2, (put_fresh _ hb).2]
    simp only [Opnd.ir, Opnd.ex, put_get_same hd]
    trivial

/-! ### Ring operations -/

def ROp.bv {w : Nat} : ROp → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- The IR instruction of a ring operation, with its `nsw`/`nuw` flags. -/
def ROp.ir {w : Nat} (op : ROp) (f : IntSpec.IntFlags) (x y : BitVec w) : IntSpec.IntW w :=
  match op with
  | .add => IntSpec.add f x y
  | .sub => IntSpec.sub f x y
  | .mul => IntSpec.mul f x y

theorem canonU_natCast (w n : Nat) : canonU w (n : Int) = ((n % 2 ^ w : Nat) : Int) := by
  unfold canonU; rw [pw_nat, Int.natCast_emod]

/-- Ring operations on representatives represent the wrapped IR result. -/
theorem rop_rep {w : Nat} (op : ROp) {x y : Int} {xv yv : BitVec w} (hx : canonU w x = xv.toNat)
    (hy : canonU w y = yv.toNat) : canonU w (op.f x y) = (op.bv xv yv).toNat := by
  cases op
  · rw [ROp.f, canonU_add, hx, hy, ROp.bv, BitVec.toNat_add, ← Int.natCast_add, canonU_natCast]
  · rw [ROp.f, canonU_sub, hx, hy, ROp.bv, BitVec.toNat_sub]
    have hy' := yv.isLt
    have e : (xv.toNat : Int) - yv.toNat = ((2 ^ w - yv.toNat + xv.toNat : Nat) : Int) - pw w := by
      rw [pw_nat]; omega
    rw [e]; unfold canonU
    rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
      ← canonU, canonU_natCast]
  · rw [ROp.f, canonU_mul, hx, hy, ROp.bv, BitVec.toNat_mul, ← Int.natCast_mul, canonU_natCast]

/-- A defined IR result of a ring instruction is the wrapped result (poison, from `nsw`/`nuw`,
is refined by it). -/
theorem rop_ir {w : Nat} {op : ROp} {f : IntSpec.IntFlags} {xv yv v : BitVec w}
    (h : op.ir f xv yv = .value v) : v = op.bv xv yv := by
  cases op <;> simp only [ROp.ir, IntSpec.add, IntSpec.sub, IntSpec.mul] at h <;> split at h <;>
    (cases h <;> rfl)

/-- `nsw`: a defined result is the exact sum, difference or product of the signed values. -/
theorem rop_nsw {w : Nat} {op : ROp} {f : IntSpec.IntFlags} {xv yv v : BitVec w} (hf : f.nsw)
    (h : op.ir f xv yv = .value v) : op.f xv.toInt yv.toInt = v.toInt := by
  cases op <;> simp only [ROp.ir, IntSpec.add, IntSpec.sub, IntSpec.mul, hf, Bool.true_and] at h <;>
    split at h <;> cases h <;> rename_i hn <;> simp only [Bool.or_eq_true, not_or] at hn
  · rw [BitVec.toInt_add_of_not_saddOverflow hn.1]; rfl
  · rw [BitVec.toInt_sub_of_not_ssubOverflow hn.1]; rfl
  · rw [BitVec.toInt_mul_of_not_smulOverflow hn.1]; rfl

/-- `nuw`: a defined result is the exact sum, difference or product of the unsigned values. -/
theorem rop_nuw {w : Nat} {op : ROp} {f : IntSpec.IntFlags} {xv yv v : BitVec w} (hf : f.nuw)
    (h : op.ir f xv yv = .value v) : op.f xv.toNat yv.toNat = v.toNat := by
  cases op <;> simp only [ROp.ir, IntSpec.add, IntSpec.sub, IntSpec.mul, hf, Bool.true_and] at h <;>
    split at h <;> cases h <;> rename_i hn <;> simp only [Bool.or_eq_true, not_or] at hn
  · rw [BitVec.toNat_add_of_not_uaddOverflow hn.2]; rfl
  · have := hn.2; simp only [BitVec.usubOverflow, decide_eq_true_eq] at this
    rw [BitVec.toNat_sub_of_not_usubOverflow hn.2, ROp.f, Int.natCast_sub (by omega)]
  · rw [BitVec.toNat_mul_of_not_umulOverflow hn.2]; rfl

theorem ir_new {s : Regs} {d : Nat} {v : Int × Int} (hd : d < s.size) :
    (Opnd.r d).ir (s.put d v) = v.1 := by
  simp only [Opnd.ir, put_get_same hd]

/-- A step that emits one instruction `i` writing the new register `st.nregs`. -/
theorem new_one {st st' : LS} {i : Ins} {P Q : Regs → Prop} (hcur : st.cur < st.blocks.size)
    (hc : st'.cur = st.cur) (hb : st'.blocks = st.blocks.modify st.cur (fun q => q.push i))
    (hn : st'.nregs = st.nregs + 1)
    (hex : ∀ s : Regs, st.nregs < s.size → P s →
      ∃ h v, execIns s h i = some (s.put st.nregs v) ∧ Q (s.put st.nregs v)) :
    ∃ is, Emits st st' is ∧ ∀ s, st'.nregs ≤ s.size → P s →
      ∃ s', Execs s is s' ∧ Frame st.nregs s s' ∧ Q s' := by
  refine ⟨[i], emits_one hcur hc hb (by omega), fun s hs hp => ?_⟩
  obtain ⟨h, v, he, hq⟩ := hex s (by omega) hp
  exact ⟨_, .cons he .nil, Frame.put s v (Nat.le_refl _), hq⟩

theorem canonS_bounds (w : Nat) (x : Int) :
    -2 ^ (w - 1) ≤ canonS w x ∧ canonS w x ≤ 2 ^ (w - 1) - 1 := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    have : canonS 0 x = 0 := by unfold canonS pw; simp
    rw [this]; simp
  · have := canonS_range w hw x; unfold pw at this; omega

theorem canonU_bounds (w : Nat) (x : Int) : 0 ≤ canonU w x ∧ canonU w x ≤ 2 ^ w - 1 := by
  have := canonU_range w x; unfold pw at this; omega

/-- `sextO` sign-extends the low `w` bits of its operand (an opaque operand gives a fresh value,
which can be that value). -/
theorem sextO_spec {w : Nat} {a : Opnd} {st : LS} (hcur : st.cur < st.blocks.size)
    (ha : a.Below st.nregs) :
    Spec (sextO w a) st (fun _ => True) fun o s => o.ir s = canonS w (a.ir s) := by
  intro o st' h
  cases a with
  | k x =>
    simp only [sextO, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], Emits.refl _, fun s _ _ => ⟨s, .nil, Frame.refl _ _, rfl⟩⟩
  | r r =>
    unfold sextO at h; simp_lm at h
    cases hd : st.data.contains r <;> simp only [hd] at h <;> simp_lm at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · refine new_one hcur rfl rfl rfl fun s hs _ => ⟨0, _, rfl, ?_⟩
      simp only []; rw [ir_new hs, (put_fresh _ ha).1]
    · refine new_one hcur rfl rfl rfl fun s hs _ => ⟨canonS w ((Opnd.r r).ir s),
        (canonS w ((Opnd.r r).ir s), canonS w ((Opnd.r r).ir s)), ?_, ?_⟩
      · have := canonS_bounds w ((Opnd.r r).ir s)
        simp only [execIns, this, and_self, ite_true]
      · simp only []; rw [ir_new hs, (put_fresh _ ha).1]

/-- `zextO` zero-extends the low `w` bits of its operand. -/
theorem zextO_spec {w : Nat} {a : Opnd} {st : LS} (hcur : st.cur < st.blocks.size)
    (ha : a.Below st.nregs) :
    Spec (zextO w a) st (fun _ => True) fun o s => o.ir s = canonU w (a.ir s) := by
  intro o st' h
  cases a with
  | k x =>
    simp only [zextO, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], Emits.refl _, fun s _ _ => ⟨s, .nil, Frame.refl _ _, rfl⟩⟩
  | r r =>
    unfold zextO at h; simp_lm at h
    cases hd : st.data.contains r <;> simp only [hd] at h <;> simp_lm at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · refine new_one hcur rfl rfl rfl fun s hs _ => ⟨0, _, rfl, ?_⟩
      simp only []; rw [ir_new hs, (put_fresh _ ha).1]
    · refine new_one hcur rfl rfl rfl fun s hs _ => ⟨canonU w ((Opnd.r r).ir s),
        (canonU w ((Opnd.r r).ir s), canonU w ((Opnd.r r).ir s)), ?_, ?_⟩
      · have := canonU_bounds w ((Opnd.r r).ir s)
        simp only [execIns, this, and_self, ite_true]
      · simp only []; rw [ir_new hs, (put_fresh _ ha).1]

/-! ### Anchored operations -/

theorem normK_rep {sg : Bool} {w : Nat} {a : Opnd} {s : Regs} {v : BitVec w} :
    Rep w s (normK sg w a) v ↔ Rep w s a v := by
  cases a with
  | r i => rfl
  | k c =>
    simp only [normK, Rep, Opnd.ir]
    cases sg <;> simp [canonU_canonU, canonU_canonS]

theorem normK_below {sg : Bool} {w n : Nat} {a : Opnd} (h : a.Below n) :
    (normK sg w a).Below n := by
  cases a <;> simp_all [normK, Opnd.Below]

/-- The range `anch` gives a fresh value standing for an operation on opaque data (as in
`Overflow.Lower.anch`). -/
def anchRange (op : AOp) (w : Nat) (a b : Opnd) : Int × Int :=
  match op, a, b with
  | .and, .k c, _ | .and, _, .k c =>
    if 0 ≤ c then (0, c)
    else if op.signedRes then (-2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
  | .urem, _, .k c =>
    if 0 < c then (0, c - 1)
    else if op.signedRes then (-2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
  | .udiv, _, .k c =>
    if 0 < c then (0, (2 ^ w - 1) / c)
    else if op.signedRes then (-2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
  | _, _, _ => if op.signedRes then (-2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)

theorem full_u {w : Nat} (v : BitVec w) :
    (0 : Int) ≤ v.toNat ∧ (v.toNat : Int) ≤ 2 ^ w - 1 := by
  have h := Int.ofNat_lt.mpr v.isLt
  rw [← pw_nat] at h; unfold pw at h; omega

theorem full_s {w : Nat} (v : BitVec w) :
    -2 ^ (w - 1) ≤ v.toInt ∧ v.toInt ≤ 2 ^ (w - 1) - 1 :=
  ⟨BitVec.le_toInt v, by have := BitVec.toInt_lt (x := v); omega⟩

/-- The fresh value can be the IR's result: its signed value for a signed operation, its
unsigned value otherwise. -/
theorem anchRange_mem {op : AOp} {w : Nat} {a b : Opnd} {xv yv v : BitVec w}
    (hr : op.Res xv yv v)
    (ha : ∀ c, a = .k c → op.signedRes = false → c = xv.toNat)
    (hb : ∀ c, b = .k c → op.signedRes = false → c = yv.toNat) :
    (anchRange op w a b).1 ≤ (if op.signedRes then v.toInt else (v.toNat : Int)) ∧
      (if op.signedRes then v.toInt else (v.toNat : Int)) ≤ (anchRange op w a b).2 := by
  have fu := full_u v
  have fs := full_s v
  cases op <;> simp only [AOp.Res] at hr <;>
    simp only [anchRange, AOp.signedRes, Bool.false_eq_true, ite_true, ite_false] at ha hb ⊢
  all_goals first | exact fs | exact fu | skip
  all_goals cases a <;> cases b <;> simp only [] <;> first | exact fu | skip
  all_goals split <;> first | exact fu | skip
  all_goals
    rename_i hc
    (try obtain rfl := ha _ rfl trivial); (try obtain rfl := hb _ rfl trivial)
    simp only []
  all_goals first
    | (obtain ⟨-, rfl⟩ := hr
       rw [BitVec.toNat_udiv, Int.natCast_ediv]
       exact ⟨Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
         Int.ediv_le_ediv hc (full_u xv).2⟩)
    | (obtain ⟨-, rfl⟩ := hr
       rw [BitVec.toNat_umod]
       have := Nat.mod_lt xv.toNat (show 0 < yv.toNat by omega)
       omega)
    | (subst hr; rw [BitVec.toNat_and]
       have := Nat.and_le_left (n := xv.toNat) (m := yv.toNat)
       have := Nat.and_le_right (n := xv.toNat) (m := yv.toNat)
       omega)

theorem anch_havoc {op : AOp} {w : Nat} {a b : Opnd} {xv yv v : BitVec w} (hr : op.Res xv yv v)
    {s : Regs} (hx : Rep w s a xv) (hy : Rep w s b yv)
    (hak : ∀ c, a = .k c → op.signedRes = false → canonU w c = c)
    (hbk : ∀ c, b = .k c → op.signedRes = false → canonU w c = c) {d : Nat}
    (hd : d < s.size) :
    ∃ h v', execIns s h (.havoc d (anchRange op w a b).1 (anchRange op w a b).2) =
      some (s.put d v') ∧ Rep w (s.put d v') (.r d) v := by
  have hm := anchRange_mem (w := w) (a := a) (b := b) hr
    (fun c e hsg => by subst e; rw [← hak _ rfl hsg]; exact hx)
    (fun c e hsg => by subst e; rw [← hbk _ rfl hsg]; exact hy)
  let hv : Int := if op.signedRes then v.toInt else v.toNat
  refine ⟨hv, (hv, hv), ?_, ?_⟩
  · simp only [execIns, hv, hm, and_self, ite_true]
  · rw [Rep, ir_new hd]
    dsimp only [hv]
    split
    · exact canonU_toInt v
    · exact canonU_nat v

theorem anch_spec {op : AOp} {w : Nat} {a b : Opnd} {st : LS} {xv yv v : BitVec w}
    (hcur : st.cur < st.blocks.size) (ha : a.Below st.nregs) (hb : b.Below st.nregs)
    {P : Regs → Prop} (hpa : ∀ s, P s → Rep w s a xv) (hpb : ∀ s, P s → Rep w s b yv)
    (hr : ∀ s, P s → op.Res xv yv v) :
    Spec (anch op w a b) st P fun o s => Rep w s o v := by
  intro o st' h
  unfold anch at h
  have hA := fun s hp => (normK_rep (sg := op.signedRes) (a := a) (s := s) (v := xv)).2 (hpa s hp)
  have hB := fun s hp => (normK_rep (sg := op.signedRes) (a := b) (s := s) (v := yv)).2 (hpb s hp)
  have ha' := normK_below (sg := op.signedRes) (w := w) ha
  have hb' := normK_below (sg := op.signedRes) (w := w) hb
  have hAk : ∀ c, normK op.signedRes w a = .k c → op.signedRes = false → canonU w c = c := by
    intro c e hs
    cases a with
    | r => simp [normK] at e
    | k c0 => simp only [normK, hs, Opnd.k.injEq] at e; rw [← e]; simp [canonU_canonU]
  have hBk : ∀ c, normK op.signedRes w b = .k c → op.signedRes = false → canonU w c = c := by
    intro c e hs
    cases b with
    | r => simp [normK] at e
    | k c0 => simp only [normK, hs, Opnd.k.injEq] at e; rw [← e]; simp [canonU_canonU]
  generalize normK op.signedRes w a = a' at h hA ha' hAk
  generalize normK op.signedRes w b = b' at h hB hb' hBk
  cases a' <;> cases b'
  case k.k x y =>
    simp_lm at h
    split at h
    · simp_lm at h
      obtain ⟨rfl, rfl⟩ := h
      refine new_one hcur rfl rfl rfl fun s hs hp => ⟨0, _, rfl, ?_⟩
      simp only []; rw [Rep, ir_new hs]; exact aop_rep (hr s hp) (hA s hp) (hB s hp) 0
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], Emits.refl _, fun s _ hp =>
        ⟨s, .nil, Frame.refl _ _, aop_rep (hr s hp) (hA s hp) (hB s hp) 0⟩⟩
  all_goals
    simp_lm at h
    try simp only [Bool.or_false, Bool.false_or] at h
    split at h <;> simp_lm at h <;> obtain ⟨rfl, rfl⟩ := h
    · refine new_one hcur rfl rfl rfl fun s hs hp => ?_
      have := anch_havoc (hr s hp) (hA s hp) (hB s hp) hAk hBk hs
      simp only [anchRange] at this
      exact this
    · refine new_one hcur rfl rfl rfl fun s hs hp => ⟨0, _, rfl, ?_⟩
      simp only []; rw [Rep, ir_new hs]; exact aop_rep (hr s hp) (hA s hp) (hB s hp) 0

/-! ### `(x << c) >> c` -/

/-- The low `m` bits of `z`, where `z` represents `x0v` in `m + c` bits. -/
theorem low_bits {m c : Nat} {x0v : BitVec (m + c)} {z : Int}
    (hz : canonU (m + c) z = x0v.toNat) :
    canonU m z = ((x0v.toNat % 2 ^ m : Nat) : Int) := by
  have hdvd : pw m ∣ pw (m + c) := by
    rw [pw_nat, pw_nat]; exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
  unfold canonU at hz ⊢
  rw [← Int.emod_emod_of_dvd z hdvd, hz, pw_nat, Int.natCast_emod]

theorem shl_toNat {m c : Nat} (x0v : BitVec (m + c)) :
    (x0v <<< c).toNat = x0v.toNat % 2 ^ m * 2 ^ c := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_mod_mul_right]

/-- `(x << c) >>> c` is the zero extension of the low `w - c` bits. -/
theorem shl_lshr_rep {w c : Nat} (hcw : c < w) (x0v : BitVec w) {z : Int}
    (hz : canonU w z = x0v.toNat) :
    canonU w (canonU (w - c) z) = ((x0v <<< c) >>> c).toNat := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + c := ⟨w - c, by omega⟩
  rw [show m + c - c = m by omega, low_bits hz, BitVec.toNat_ushiftRight, shl_toNat,
    Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos c)]
  apply canonU_eq (Int.natCast_nonneg _)
  rw [pw_nat]
  apply Int.ofNat_lt.mpr
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m))
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- `(x << c) >> c` (arithmetic) is the sign extension of the low `w - c` bits. -/
theorem shl_ashr_rep {w c : Nat} (hcw : c < w) (x0v : BitVec w) {z : Int}
    (hz : canonU w z = x0v.toNat) :
    canonU w (canonS (w - c) z) = ((x0v <<< c).sshiftRight c).toNat := by
  rw [← canonU_toInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 + c := ⟨w - c - 1, by omega⟩
  have hl := low_bits (m := m + 1) hz
  rw [show m + 1 + c - c = m + 1 by omega]
  unfold canonS
  rw [show canonU (m + 1) z = z % pw (m + 1) from rfl] at hl
  rw [hl, BitVec.toInt_eq_toNat_cond, shl_toNat, show m + 1 - 1 = m by omega]
  have hC := Nat.two_pow_pos c
  have hL := Nat.mod_lt x0v.toNat (Nat.two_pow_pos (m + 1))
  generalize x0v.toNat % 2 ^ (m + 1) = L at hL ⊢
  have e1 : (2 : Nat) ^ (m + 1 + c) = 2 * 2 ^ m * 2 ^ c := by
    rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
  have e2 : pw (m + 1) = 2 * ((2 ^ m : Nat) : Int) := by rw [pw_succ, pw_nat]
  have e3 : pw m = ((2 ^ m : Nat) : Int) := pw_nat m
  rw [e1, e2, e3]
  by_cases hc : L < 2 ^ m
  · have : 2 * (L * 2 ^ c) < 2 * 2 ^ m * 2 ^ c := by
      rw [← Nat.mul_assoc]; exact (Nat.mul_lt_mul_right hC).mpr (by omega)
    simp only [this, ite_true, show (L : Int) < ((2 ^ m : Nat) : Int) by omega]
    rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_pow, Int.mul_ediv_cancel _ (by
      exact Int.ne_of_gt (Int.pow_pos (by decide)))]
  · have : ¬ 2 * (L * 2 ^ c) < 2 * 2 ^ m * 2 ^ c := by
      rw [← Nat.mul_assoc]; intro h; exact hc (by have := (Nat.mul_lt_mul_right hC).mp h; omega)
    simp only [this, ite_false, show ¬ (L : Int) < ((2 ^ m : Nat) : Int) by omega]
    have : ((L * 2 ^ c : Nat) : Int) - ((2 * 2 ^ m * 2 ^ c : Nat) : Int) =
        ((L : Int) - 2 * ((2 ^ m : Nat) : Int)) * (2 ^ c : Int) := by
      push_cast; rw [Int.sub_mul]
    rw [this, show ((2 ^ c : Nat) : Int) = (2 : Int) ^ c by norm_cast,
      Int.mul_ediv_cancel _ (Int.ne_of_gt (Int.pow_pos (by decide : (0 : Int) < 2)))]

/-! ### `binInt` -/

theorem ring_rep {op : ROp} {a b : Opnd} {st : LS} {w : Nat} {xv yv : BitVec w}
    (hcur : st.cur < st.blocks.size) (ha : a.Below st.nregs) (hb : b.Below st.nregs) :
    Spec (ring op a b) st (fun s => Rep w s a xv ∧ Rep w s b yv) fun o s =>
      Rep w s o (op.bv xv yv) :=
  (ring_spec hcur ha hb).imp (fun _ _ => trivial) fun _ _ _ hp hf hq => by
    rw [Rep, hq.1, hf.ir ha, hf.ir hb]; exact rop_rep op hp.1 hp.2

/-- `add`/`sub`/`mul nsw` with a defined IR result: if the operands' exact values are the IR's
signed values, so is the result's (the model's `ex` tracks the IR across `nsw` arithmetic). -/
theorem ring_nsw {op : ROp} {f : IntSpec.IntFlags} {a b : Opnd} {st : LS} {w : Nat}
    {xv yv v : BitVec w} (hcur : st.cur < st.blocks.size) (ha : a.Below st.nregs)
    (hb : b.Below st.nregs) (hf : f.nsw) (hv : op.ir f xv yv = .value v) :
    Spec (ring op a b) st (fun s => a.ex s = xv.toInt ∧ b.ex s = yv.toInt)
      fun o s => o.ex s = v.toInt :=
  (ring_spec hcur ha hb).imp (fun _ _ => trivial) fun _ _ _ hp hf' hq => by
    rw [hq.2, hf'.ex ha, hf'.ex hb, hp.1, hp.2]; exact rop_nsw hf hv

/-- The same for `nuw` and the unsigned values. -/
theorem ring_nuw {op : ROp} {f : IntSpec.IntFlags} {a b : Opnd} {st : LS} {w : Nat}
    {xv yv v : BitVec w} (hcur : st.cur < st.blocks.size) (ha : a.Below st.nregs)
    (hb : b.Below st.nregs) (hf : f.nuw) (hv : op.ir f xv yv = .value v) :
    Spec (ring op a b) st (fun s => a.ex s = xv.toNat ∧ b.ex s = yv.toNat)
      fun o s => o.ex s = v.toNat :=
  (ring_spec hcur ha hb).imp (fun _ _ => trivial) fun _ _ _ hp hf' hq => by
    rw [hq.2, hf'.ex ha, hf'.ex hb, hp.1, hp.2]; exact rop_nuw hf hv

/-- The IR's integer binary instruction (`Sem.IntSpec`): a fault, poison, or a value. -/
def irBin {w : Nat} (op : BinOp) (f : IntSpec.IntFlags) (x y : BitVec w) :
    Except Fault (IntSpec.IntW w) :=
  match op with
  | .add => pure (IntSpec.add f x y)
  | .sub => pure (IntSpec.sub f x y)
  | .mul => pure (IntSpec.mul f x y)
  | .and => pure (IntSpec.and x y)
  | .or => pure (IntSpec.or x y)
  | .xor => pure (IntSpec.xor x y)
  | .shl => pure (IntSpec.shl f x y)
  | .lshr => pure (IntSpec.lshr f x y)
  | .ashr => pure (IntSpec.ashr f x y)
  | .udiv => IntSpec.udiv f x y
  | .urem => IntSpec.urem x y
  | .sdiv => IntSpec.sdiv f x y
  | .srem => IntSpec.srem x y
  | _ => throw (.unsupported "float operation on integers")

/-- `a` is defined by `shl x0, c`: the pattern `binInt` reads for `(x << c) >> c`. -/
def ShlDef (e : Env) (a x0 : Value) (c : Int) : Prop :=
  ∃ n t i t', a = .local n t ∧ e.defs.get? n = some i ∧ i.op = .bin .shl x0 (.int t' c)

/-- Lowering `u` with `val` gives an operand that represents `v`, below the registers allocated
so far. -/
def ValRep (w : Nat) (val : Value → LM RV) (u : Value) (v : BitVec w) : Prop :=
  ∀ st, st.cur < st.blocks.size →
    Spec (val u) st (fun _ => True) (fun r s => ∀ w' o, r = .int w' o → Rep w s o v) ∧
    ∀ w' o st', (val u).run st = .ok (.int w' o, st') → o.Below st'.nregs

/-! Defined IR results of the operations `binInt` lowers to an anchored operation. -/

theorem res_div {w : Nat} {f : IntSpec.IntFlags} {x y v : BitVec w} :
    (IntSpec.udiv f x y = .ok (.value v) → AOp.udiv.Res x y v) ∧
    (IntSpec.urem x y = .ok (.value v) → AOp.urem.Res x y v) ∧
    (IntSpec.sdiv f x y = .ok (.value v) → AOp.sdiv.Res x y v) ∧
    (IntSpec.srem x y = .ok (.value v) → AOp.srem.Res x y v) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [IntSpec.udiv, IntSpec.urem, IntSpec.sdiv, IntSpec.srem] at h <;>
    repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; cases h;
       first | exact ⟨by assumption, rfl⟩ | exact ⟨by assumption, by assumption, rfl⟩)

theorem res_shift {w : Nat} {f : IntSpec.IntFlags} {x y v : BitVec w} :
    (IntSpec.shl f x y = .value v → AOp.shl.Res x y v) ∧
    (IntSpec.lshr f x y = .value v → AOp.lshr.Res x y v) ∧
    (IntSpec.ashr f x y = .value v → AOp.ashr.Res x y v) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [IntSpec.shl, IntSpec.lshr, IntSpec.ashr] at h <;>
    repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨by omega, rfl⟩)

/-- A constant operand in `[0, w)` that represents `yv` is `yv`. -/
theorem rep_k {w : Nat} {c : Int} {yv : BitVec w} (h : canonU w c = yv.toNat) (h0 : 0 ≤ c)
    (h1 : c < w) : yv.toNat = c.toNat := by
  have hw : (w : Int) < pw w := by
    rw [pw_nat]; exact Int.ofNat_lt.mpr (Nat.lt_two_pow_self)
  rw [canonU_eq h0 (by omega)] at h
  omega

theorem pow_toNat {w n : Nat} (hn : n < w) : (BitVec.ofNat w (2 ^ n)).toNat = 2 ^ n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)

theorem pow_rep {w n : Nat} (hn : n < w) (s : Regs) :
    Rep w s (.k (2 ^ n)) (BitVec.ofNat w (2 ^ n)) := by
  rw [Rep, pow_toNat hn, Opnd.ir, show (2 : Int) ^ n = ((2 ^ n : Nat) : Int) by norm_cast,
    canonU_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)]

theorem spec_throw {α : Type} (msg : String) (st : LS) (P : Regs → Prop)
    (Q : α → Regs → Prop) :
    Spec (throw msg : LM α) st P Q := by
  intro o st' h; cases h

/-- `binInt`'s `(x << c) >> c` path: `val x0`, then an extension of its result, or else the
general lowering `k r`. -/
theorem pair_spec {val : Value → LM RV} {x0 : Value} {w : Nat} {x0v v : BitVec w} {st : LS}
    {P : Regs → Prop} {k : RV → LM Opnd} (hcur : st.cur < st.blocks.size)
    (hval : ValRep w val x0 x0v) (hP : ∀ s s', P s → Frame st.nregs s s' → P s')
    (hint : ∀ w' o st1, st1.cur < st1.blocks.size → st.nregs ≤ st1.nregs →
      o.Below st1.nregs →
      Spec (k (.int w' o)) st1 (fun s => P s ∧ Rep w s o x0v) fun o s => Rep w s o v)
    (hrest : ∀ r st1, st1.cur < st1.blocks.size → st.nregs ≤ st1.nregs →
      (∀ w' o, r ≠ .int w' o) → Spec (k r) st1 P fun o s => Rep w s o v) :
    Spec (val x0 >>= k) st P fun o s => Rep w s o v := by
  have h1 := (hval st hcur).1.imp (P' := P)
    (Q' := fun r s => P s ∧ ∀ w' o, r = .int w' o → Rep w s o x0v) (fun _ _ => trivial)
    fun _ s s' hp hf hq => ⟨hP s s' hp hf, hq⟩
  refine Spec.bind h1 fun r st1 hrun => ?_
  obtain ⟨is, he, -⟩ := (hval st hcur).1 r st1 hrun
  have hc1 : st1.cur < st1.blocks.size := by rw [he.cur, he.size]; exact hcur
  cases r
  case int w' o =>
    exact (hint w' o st1 hc1 he.nregs ((hval st hcur).2 w' o st1 hrun)).imp
      (fun _ hq => ⟨hq.1, hq.2 w' o rfl⟩) fun _ _ _ _ _ q => q
  all_goals
    exact (hrest _ st1 hc1 he.nregs (by intro _ _ h; cases h)).imp (fun _ hq => hq.1)
      fun _ _ _ _ _ q => q

theorem frame_rep {n w : Nat} {s s' : Regs} {a : Opnd} {v : BitVec w} (hf : Frame n s s')
    (ha : a.Below n) (h : Rep w s a v) : Rep w s' a v := by
  rw [Rep, hf.ir ha]; exact h

theorem mul_pow_eq {w n : Nat} (hn : n < w) (xv : BitVec w) :
    (xv * BitVec.ofNat w (2 ^ n)).toNat = (xv <<< n).toNat := by
  rw [BitVec.toNat_mul, pow_toNat hn, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem or_add {w k : Nat} {xv yv : BitVec w} (hx : xv.toNat % 2 ^ k = 0) (hy : yv.toNat < 2 ^ k) :
    (xv ||| yv).toNat = (xv + yv).toNat := by
  have e : xv.toNat ||| yv.toNat = xv.toNat + yv.toNat := by
    have := Nat.div_add_mod xv.toNat (2 ^ k)
    rw [hx, Nat.add_zero] at this
    rw [← this, Nat.two_pow_add_eq_or_of_lt hy]
  rw [BitVec.toNat_or, BitVec.toNat_add, e]
  exact (Nat.mod_eq_of_lt (e ▸ (xv ||| yv).isLt)).symm

/-- `binInt`'s match for the `(x << c) >> c` pattern found `x0`: `a` is `shl x0, c`. -/
theorem shlDef_of {e : Env} {a x0 : Value} {c : Int}
    (h : (match a with
      | Value.local n _ =>
        match e.defs.get? n with
        | some i =>
          match i.op with
          | Op.bin BinOp.shl x0 (Value.int _ c') => if (c' == c) = true then some x0 else none
          | _ => none
        | none => none
      | _ => none) = some x0) : ShlDef e a x0 c := by
  split at h
  · next n t =>
    split at h
    · next i hi =>
      split at h
      · next x1 t' c' hop =>
        split at h
        · next hc =>
          cases h
          simp only [beq_iff_eq] at hc
          exact ⟨n, t, i, t', rfl, hi, by rw [hop, hc]⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The lowering of an integer binary instruction `op` with operands `a`, `b` (lowered to `x`,
`y`) is correct: if the IR gives the defined value `v` on the values `xv`, `yv`, the result
operand represents `v` whenever `x`, `y` represent `xv`, `yv`. -/
theorem binInt_spec {e : Env} {val : Value → LM RV} {op : BinOp} {f : IntSpec.IntFlags}
    {w : Nat} {a b : Value} {x y : Opnd} {xv yv v : BitVec w} {st : LS}
    (hcur : st.cur < st.blocks.size) (hx : x.Below st.nregs) (hy : y.Below st.nregs)
    (hv : irBin op f xv yv = .ok (.value v))
    (htz : op = .or → xv.toNat % 2 ^ trailingZeros e tzDepth a = 0)
    (hpair : ∀ x0 c, ShlDef e a x0 c → 0 < c → c < w →
      ∃ x0v : BitVec w, xv = x0v <<< c.toNat ∧ ValRep w val x0 x0v) :
    Spec (binInt e val op w a b x y) st (fun s => Rep w s x xv ∧ Rep w s y yv)
      fun o s => Rep w s o v := by
  cases op <;> unfold binInt <;> simp (config := {decide := true}) only [ite_true, ite_false]
  case add => obtain rfl := rop_ir (op := .add) (Except.ok.inj hv); exact ring_rep hcur hx hy
  case sub => obtain rfl := rop_ir (op := .sub) (Except.ok.inj hv); exact ring_rep hcur hx hy
  case mul => obtain rfl := rop_ir (op := .mul) (Except.ok.inj hv); exact ring_rep hcur hx hy
  case and | xor =>
    exact anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2) fun _ _ => by cases hv; rfl
  case udiv =>
    exact anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2)
      fun _ _ => (res_div (f := f)).1 hv
  case urem =>
    exact anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2)
      fun _ _ => (res_div (f := f)).2.1 hv
  case sdiv =>
    exact anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2)
      fun _ _ => (res_div (f := f)).2.2.1 hv
  case srem =>
    exact anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2)
      fun _ _ => (res_div (f := f)).2.2.2 hv
  case shl =>
    have hres := (res_shift (f := f)).1 (Except.ok.inj hv)
    have gen := anch_spec (op := .shl) (P := fun s => Rep w s x xv ∧ Rep w s y yv) hcur hx hy
      (fun _ h => h.1) (fun _ h => h.2)
      fun _ _ => hres
    split
    · next c =>
      split
      · next hc =>
        refine (ring_rep (b := .k (2 ^ c.toNat)) (yv := BitVec.ofNat w (2 ^ c.toNat)) hcur hx
          trivial).imp
          (fun s hp => ⟨hp.1, pow_rep (by omega) s⟩) fun o s s' hp _ hq => ?_
        have hyc := rep_k hp.2 hc.1 hc.2
        rw [Rep] at hq ⊢
        rw [hq, ROp.bv, mul_pow_eq (by omega), hres.2, BitVec.shiftLeft_eq', hyc]; rfl
      · exact gen
    · exact gen
  case or =>
    have hres : v = xv ||| yv := by cases hv; rfl
    have gen := anch_spec (op := .or) (P := fun s => Rep w s x xv ∧ Rep w s y yv) hcur hx hy
      (fun _ h => h.1) (fun _ h => h.2)
      fun _ _ => hres
    split
    · next c =>
      split
      · next hc =>
        refine (ring_rep hcur hx hy).imp (fun _ h => h) fun o s s' hp _ hq => ?_
        have hyc : yv.toNat < 2 ^ trailingZeros e tzDepth a := by
          have h2 := hp.2
          simp only [Rep, Opnd.ir, canonU] at h2
          have h3 := Int.emod_add_ediv_mul c (pw w)
          have h4 := Int.ediv_nonneg hc.1 (Int.le_of_lt (pw_pos w))
          have h5 := Int.mul_nonneg h4 (Int.le_of_lt (pw_pos w))
          have h6 : (yv.toNat : Int) < ((2 ^ trailingZeros e tzDepth a : Nat) : Int) := by
            push_cast; omega
          exact Int.ofNat_lt.mp h6
        rw [Rep] at hq ⊢
        rw [hq, ROp.bv, hres, or_add (htz rfl) hyc]
      · exact gen
    · exact gen
  case lshr =>
    have hres := (res_shift (f := f)).2.1 (Except.ok.inj hv)
    split
    · next c =>
      have rest : ∀ st1 : LS, st1.cur < st1.blocks.size → st.nregs ≤ st1.nregs →
          Spec (if 0 ≤ c ∧ c < ↑w then anch AOp.udiv w x (Opnd.k (2 ^ c.toNat))
            else anch AOp.lshr w x (Opnd.k c)) st1
            (fun s => Rep w s x xv ∧ Rep w s (.k c) yv) fun o s => Rep w s o v := by
        intro st1 hc1 hn
        split
        · next hc =>
          refine anch_spec (b := .k (2 ^ c.toNat)) hc1 (hx.mono hn) trivial (fun _ h => h.1)
            (fun s _ => pow_rep (by omega) s) fun s h => ⟨fun h0 => ?_, ?_⟩
          · have := pow_toNat (w := w) (n := c.toNat) (by omega)
            rw [h0] at this; have := Nat.two_pow_pos c.toNat; simp at *; omega
          · apply BitVec.eq_of_toNat_eq
            rw [hres.2, BitVec.toNat_udiv, pow_toNat (by omega), BitVec.ushiftRight_eq',
              BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rep_k (c := c) h.2 hc.1 hc.2]
        · exact anch_spec hc1 (hx.mono hn) (hy.mono hn) (fun _ h => h.1) (fun _ h => h.2)
            fun _ _ => hres
      split
      · next x0 hx0 =>
        split
        · next hc =>
          obtain ⟨x0v, hxv, hval⟩ := hpair x0 c (shlDef_of hx0) hc.1 hc.2
          refine pair_spec hcur hval (fun s s' hp hf => ⟨frame_rep hf hx hp.1, hp.2⟩) ?_ ?_
          · intro w' o st1 hc1 _ ho
            have hmask_lt : 2 ^ (w - c.toNat) - 1 < 2 ^ w :=
              Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
                (Nat.pow_le_pow_right (by decide) (Nat.sub_le w c.toNat))
            have hmask_val :
                (BitVec.ofNat w (2 ^ (w - c.toNat) - 1)).toNat = 2 ^ (w - c.toNat) - 1 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask_lt]
            refine anch_spec (op := .and) (w := w) (b := .k (2 ^ (w - c.toNat) - 1))
              (xv := x0v) (yv := BitVec.ofNat w (2 ^ (w - c.toNat) - 1)) (v := v)
              hc1 ho trivial (fun _ hp => hp.2) (fun s _ => ?_) fun s hp => ?_
            · rw [Rep, Opnd.ir, hmask_val,
                show (2 : Int) ^ (w - c.toNat) - 1 = ((2 ^ (w - c.toNat) - 1 : Nat) : Int) by
                  rw [Int.ofNat_sub (Nat.two_pow_pos _)]; norm_cast,
                canonU_natCast, Nat.mod_eq_of_lt hmask_lt]
            · simp only [AOp.Res]
              apply BitVec.eq_of_toNat_eq
              rw [hres.2, hxv, BitVec.ushiftRight_eq', rep_k (c := c) hp.1.2 (by omega) hc.2,
                BitVec.toNat_and, hmask_val, Nat.and_two_pow_sub_one_eq_mod]
              obtain ⟨m, rfl⟩ : ∃ m, w = m + c.toNat := ⟨w - c.toNat, by omega⟩
              rw [show m + c.toNat - c.toNat = m by omega, BitVec.toNat_ushiftRight, shl_toNat,
                Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos c.toNat)]
          · intro r st1 hc1 hn hr
            cases r
            case int w' o => exact absurd rfl (hr w' o)
            all_goals exact rest st1 hc1 hn
        · exact rest st hcur (Nat.le_refl _)
      · exact rest st hcur (Nat.le_refl _)
    · exact anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2) fun _ _ => hres
  case ashr =>
    have hres := (res_shift (f := f)).2.2 (Except.ok.inj hv)
    split
    · next c =>
      have rest : ∀ st1 : LS, st1.cur < st1.blocks.size → st.nregs ≤ st1.nregs →
          Spec (anch AOp.ashr w x (Opnd.k c)) st1
            (fun s => Rep w s x xv ∧ Rep w s (.k c) yv) fun o s => Rep w s o v :=
        fun st1 hc1 hn => anch_spec hc1 (hx.mono hn) (hy.mono hn) (fun _ h => h.1) (fun _ h => h.2)
          fun _ _ => hres
      split
      · next x0 hx0 =>
        split
        · next hc =>
          obtain ⟨x0v, hxv, hval⟩ := hpair x0 c (shlDef_of hx0) hc.1 hc.2
          refine pair_spec hcur hval (fun s s' hp hf => ⟨frame_rep hf hx hp.1, hp.2⟩) ?_ ?_
          · intro w' o st1 hc1 _ ho
            refine (sextO_spec (w := w - c.toNat) hc1 ho).imp (fun _ _ => trivial)
              fun o' s s' hp hf hq => ?_
            rw [Rep, hq, hf.ir ho, shl_ashr_rep (by omega) x0v hp.2, hres.2, hxv,
              rep_k (c := c) hp.1.2 (by omega) hc.2]
          · intro r st1 hc1 hn hr
            cases r
            case int w' o => exact absurd rfl (hr w' o)
            all_goals exact rest st1 hc1 hn
        · exact rest st hcur (Nat.le_refl _)
      · exact rest st hcur (Nat.le_refl _)
    · exact anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2) fun _ _ => hres
  all_goals exact spec_throw _ _ _ _
end AIRLean.Overflow
