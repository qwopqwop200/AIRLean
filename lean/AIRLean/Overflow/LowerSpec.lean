import AIRLean.Overflow.LowerProof
import AIRLean.Sem.Int

/-!
# The rest of the overflow lowering is correct

`Overflow/LowerProof.lean` proves the lowering of integer binary instructions (`binInt_spec`).
This file proves the other constructs of `Overflow.Lower` against the same IR semantics
(`Sem.IntSpec` for integers, `Sem.Layout` for `getelementptr`), in the same form: a lowering
step meets `Spec m st P Q` (every successful run appends instructions that take registers
satisfying `P` to registers satisfying `Q` of its result, for some havoc choice, writing only
the registers it allocated).

* `dataVal_spec`, `value_undef`: an opaque value (loaded data, a call result, `undef`, `poison`)
  is a havoc that can take the IR's value; for a value wider than 40 bits the realism range
  `±2^40` (`srcRange`, matching the former Python analysis's leaves) is a hypothesis (`DataFits`).
* `value_int`: an integer constant represents its two's complement value.
* `castRV_spec`: `zext`, `sext`, `trunc` and a same-width `bitcast` represent `Sem.IntSpec`'s
  `resize`/`sext`; other casts are opaque values.
* `cmp_eval`, `nz_eval`: the conditions the lowering builds for `icmp` and for an `i1` value
  evaluate to the IR's condition (`IntSpec.icmp`).
* `selectRV_int`, `selectRV_ptr`: `select` on integers and on pointers into one buffer.
* `minmax_spec`: a `min`/`max` call (`minmax?`) is the anchored `smin`/`smax`/`umin`/`umax`.
* `gepScale_spec`, `gepIdx_spec`, `gepWith_spec`: the offset a `getelementptr` into a kernel
  buffer adds is `Layout.gepOffset` (`Sem.Layout`, the interpreter's layout), modulo `2^64`,
  given operands that represent the base offset (`ValPtr`) and the indices (`IdxArgs`);
  `ofModule_resolve`: the lowering's layout resolves named types as the module does.
* `applyMoves_get`, `applyMoves_other`: phi moves on an edge are parallel (every source is read
  before any write).

Not proved here: that the operand lowering (`value`/`remat` of SSA locals) returns the
registers of the instruction that defined the value (SSA dominance), the CFG simulation
(branches, phi edges, loop-counter ranges), and that `lowerKernel` assembles the emitted
instructions into the `Prog` (the prelude in block 0, one block per IR block). These compose
the lemmas above into one theorem about a whole kernel; they stay tested
(`tests/lean/test_lean_overflow.py`, checking the Lean analysis directly against frozen answers).
-/

namespace AIRLean.Overflow
open AIRLean.IR AIRLean.Sem

/-- Unfold a run of the lowering's state monad. -/
local macro "simp_lm" " at " h:ident : tactic => `(tactic| simp only [isData, freshData, newReg,
  emit, StateT.run, bind, StateT.bind, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify,
  MonadState.modifyGet, pure, StateT.pure, Except.pure, Except.bind, get, getThe, MonadStateOf.get,
  StateT.get, Except.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, dataVal,
  MonadStateOf.set, StateT.set, set] at $h:ident)

/-! ### Spec combinators -/

theorem Spec.ret {α : Type} {a : α} {st : LS} {P : Regs → Prop} {Q : α → Regs → Prop}
    (h : ∀ s, P s → Q a s) : Spec (pure a : LM α) st P Q := by
  intro o st' hr
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨[], Emits.refl _, fun s _ hp => ⟨s, .nil, Frame.refl _ _, h s hp⟩⟩

/-- `P` is kept by every run that only writes registers from `n` on. -/
def Stable (n : Nat) (P : Regs → Prop) : Prop := ∀ s s', P s → Frame n s s' → P s'

theorem Stable.mono {n m : Nat} {P : Regs → Prop} (h : Stable n P) (hm : n ≤ m) : Stable m P :=
  fun s s' hp hf => h s s' hp ⟨hf.1, fun i hi => hf.2 i (by omega)⟩

theorem Stable.and {n : Nat} {P P' : Regs → Prop} (h : Stable n P) (h' : Stable n P') :
    Stable n fun s => P s ∧ P' s :=
  fun s s' hp hf => ⟨h s s' hp.1 hf, h' s s' hp.2 hf⟩

theorem stable_rep {n w : Nat} {a : Opnd} {v : BitVec w} (ha : a.Below n) :
    Stable n fun s => Rep w s a v :=
  fun _ _ hp hf => frame_rep hf ha hp

theorem stable_true (n : Nat) : Stable n fun _ => True := fun _ _ _ _ => trivial

/-- A stable frame condition rides along a step. -/
theorem Spec.frame {α : Type} {m : LM α} {st : LS} {P F : Regs → Prop} {Q : α → Regs → Prop}
    (h : Spec m st P Q) (hF : Stable st.nregs F) :
    Spec m st (fun s => P s ∧ F s) fun o s => Q o s ∧ F s :=
  h.imp (fun _ hp => hp.1) fun _ s s' hp hf hq => ⟨hq, hF s s' hp.2 hf⟩

/-- A step that keeps the current block and the register count does nothing to registers. -/
theorem Spec.of_eq {α : Type} {m : LM α} {st : LS} {P : Regs → Prop} {Q : α → Regs → Prop}
    (h : ∀ o st', m.run st = .ok (o, st') → st'.cur = st.cur ∧ st'.blocks = st.blocks ∧
      st'.nregs = st.nregs ∧ ∀ s, P s → Q o s) : Spec m st P Q := by
  intro o st' hr
  obtain ⟨hc, hb, hn, hq⟩ := h o st' hr
  refine ⟨[], ⟨hc, by rw [hb], by omega, by simp [blockIns, hb]⟩, fun s _ hp =>
    ⟨s, .nil, Frame.refl _ _, hq s hp⟩⟩

/-- Every operand a step returns is below the registers allocated after it. -/
def Below {α : Type} (m : LM α) (st : LS) (B : α → Nat → Prop) : Prop :=
  ∀ o st', m.run st = .ok (o, st') → B o st'.nregs

/-! ### Opaque values -/

/-- An IR value an opaque `w`-bit source may take: any, except that a value wider than 40 bits
is below `2^40` in magnitude (the realism range of `srcRange`). -/
def DataFits (w : Nat) (v : BitVec w) : Prop :=
  w ≤ 40 ∨ (-2 ^ 40 ≤ v.toInt ∧ v.toInt ≤ 2 ^ 40 - 1)

theorem dataFits_zero (w : Nat) : DataFits w 0 := by
  right; simp

theorem pow_le_2_39 {w : Nat} (h : w ≤ 40) : (2 : Int) ^ (w - 1) ≤ 2 ^ 39 := by
  have : 2 ^ (w - 1) ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast this

/-- A value of `srcRange w true false` represents `v`. -/
theorem srcRange_rep {w : Nat} {v : BitVec w} (hv : DataFits w v) :
    ∃ h : Int, (srcRange w true false).1 ≤ h ∧ h ≤ (srcRange w true false).2 ∧
      canonU w h = v.toNat := by
  have fs := full_s v
  by_cases h1 : w = 1
  · subst h1
    have := v.isLt
    refine ⟨v.toNat, ?_, ?_, canonU_nat v⟩ <;> simp [srcRange] <;> omega
  · have hr : srcRange w true false = if w > 40 then (-2 ^ 40, 2 ^ 40 - 1)
        else (-2 ^ (w - 1), 2 ^ (w - 1) - 1) := by
      simp [srcRange, h1]
    refine ⟨v.toInt, ?_, ?_, canonU_toInt v⟩ <;> rw [hr] <;> split <;>
      rcases hv with hv | hv <;> first | omega | (simp only; omega)

theorem dataVal_spec {w : Nat} {v : BitVec w} {st : LS} (hcur : st.cur < st.blocks.size)
    (hv : DataFits w v) : Spec (dataVal w) st (fun _ => True) fun o s => Rep w s o v := by
  intro o st' h
  simp_lm at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨x, hlo, hhi, hx⟩ := srcRange_rep hv
  refine ⟨[_], emits_one hcur rfl rfl (by simp), fun s hs _ => ?_⟩
  have hd : st.nregs < s.size := by simp only at hs; omega
  refine ⟨_, .cons (h := x) (s1 := s.put st.nregs (x, x))
    (by simp only [execIns, hlo, hhi, and_self, ite_true]) .nil,
     Frame.put s _ (Nat.le_refl _), ?_⟩
  show canonU w ((Opnd.r st.nregs).ir (s.put st.nregs (x, x))) = _
  rw [ir_new hd]; exact hx

theorem dataVal_below {w : Nat} {st : LS} : Below (dataVal w) st fun o n => o.Below n := by
  intro o st' h
  simp_lm at h
  obtain ⟨rfl, rfl⟩ := h
  simp [Opnd.Below]

/-! ### Operands -/

/-- An integer constant is its own representative: `v` as written (possibly negative) stands
for its `w`-bit two's complement value. -/
theorem value_int {e : Env} {t : Ty} {v : Int} {w : Nat} {st : LS} (hb : bitsOf e.m t = some w) :
    Spec (value e (.int t v)) st (fun _ => True) fun r s =>
      ∀ w' o, r = .int w' o → w' = w ∧ o = .k v ∧ Rep w s o (BitVec.ofInt w v) := by
  simp only [value, valueFuel, valueF, hb]
  exact Spec.ret fun s _ w' o h => by
    cases h; refine ⟨rfl, rfl, ?_⟩
    rw [Rep, Opnd.ir, BitVec.toNat_ofInt]; unfold canonU; rw [pw_nat]; push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide))))]

/-- `undef` and `poison` of an integer type: a havoc, which can be any value the IR picks (within
`DataFits`). -/
theorem value_undef {e : Env} {t : Ty} {w : Nat} {v : BitVec w} {st : LS}
    (hcur : st.cur < st.blocks.size) (ht : e.m.resolve t = .int w) (hv : DataFits w v) :
    Spec (value e (.undef t)) st (fun _ => True) (fun r s => ∀ w' o, r = .int w' o → Rep w s o v) ∧
      Spec (value e (.poison t)) st (fun _ => True) (fun r s => ∀ w' o, r = .int w' o → Rep w s o v) := by
  constructor <;> simp only [value, valueFuel, valueF, ht] <;>
    exact Spec.bind (dataVal_spec hcur hv) fun o _ _ => Spec.ret fun s h w' o' e => by cases e; exact h

/-! ### Casts -/

/-- The casts `castRV` models, with their width conditions (LLVM: `zext`/`sext` widen, `trunc`
narrows, an integer `bitcast` keeps the width). -/
def CastOK (op : CastOp) (ws wd : Nat) : Prop :=
  match op with
  | .zext => ws ≤ wd
  | .sext => 0 < ws ∧ ws ≤ wd
  | .trunc => 0 < wd ∧ wd ≤ ws
  | .bitcast => wd = ws
  | _ => False

/-- The IR's cast (`IntSpec.resize`, `IntSpec.sext`). -/
def castBV (op : CastOp) (wd : Nat) {ws : Nat} (x : BitVec ws) : BitVec wd :=
  match op with
  | .sext => IntSpec.sext wd x
  | _ => IntSpec.resize wd x

theorem canonU_mod_le {a b : Nat} (h : a ≤ b) (x : Int) : canonU a (canonU b x) = canonU a x := by
  have hd : pw a ∣ pw b := by
    rw [pw_nat, pw_nat]; exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)
  unfold canonU
  exact Int.emod_emod_of_dvd x hd

theorem trunc_rep {ws wd : Nat} (h : wd ≤ ws) {s : Regs} {x : Opnd} {xv : BitVec ws}
    (hx : Rep ws s x xv) : Rep wd s x (xv.setWidth wd) := by
  rw [Rep, ← canonU_mod_le h, hx, BitVec.toNat_setWidth, canonU_natCast]

theorem castRV_spec {op : CastOp} {dst : Ty} {m : Module} {ws wd : Nat} {x : Opnd}
    {xv : BitVec ws} {st : LS} (hcur : st.cur < st.blocks.size) (hx : x.Below st.nregs)
    (hb : bitsOf m dst = some wd) (hok : CastOK op ws wd) :
    Spec (castRV op dst m (.int ws x)) st (fun s => Rep ws s x xv) fun r s =>
      ∃ o, r = .int wd o ∧ Rep wd s o (castBV op wd xv) := by
  cases op <;> simp only [CastOK] at hok <;> simp only [castRV, hb, castBV]
  case zext =>
    refine Spec.bind (((zextO_spec (w := ws) hcur hx).frame (stable_rep hx)).imp
      (fun _ h => ⟨trivial, h⟩) fun _ _ _ _ _ h => h) fun o st1 _ => Spec.ret fun s hp => ⟨o, rfl, ?_⟩
    have hlt : xv.toNat < 2 ^ wd := Nat.lt_of_lt_of_le xv.isLt (Nat.pow_le_pow_right (by decide) hok)
    rw [Rep, hp.1, show canonU ws (x.ir s) = xv.toNat from hp.2, IntSpec.resize,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
    exact canonU_eq (Int.natCast_nonneg _) (by rw [pw_nat]; exact Int.ofNat_lt.mpr hlt)
  case sext =>
    refine Spec.bind (((sextO_spec (w := ws) hcur hx).frame (stable_rep hx)).imp
      (fun _ h => ⟨trivial, h⟩) fun _ _ _ _ _ h => h) fun o st1 _ => Spec.ret fun s hp => ⟨o, rfl, ?_⟩
    rw [Rep, hp.1, canonS_congr (hp.2.trans (canonU_nat xv).symm), canonS_nat, IntSpec.sext,
      ← canonU_toInt, BitVec.toInt_signExtend_of_le hok.2]
  case trunc =>
    split
    · next hlt =>
      have hmask_lt : 2 ^ wd - 1 < 2 ^ ws :=
        Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos wd) (by decide))
          (Nat.pow_le_pow_right (by decide) hok.2)
      have hmask_val : (BitVec.ofNat ws (2 ^ wd - 1)).toNat = 2 ^ wd - 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask_lt]
      have hmask_rep : ∀ s, Rep ws s (.k (2 ^ wd - 1)) (BitVec.ofNat ws (2 ^ wd - 1)) := by
        intro s
        rw [Rep, Opnd.ir, hmask_val,
          show (2 : Int) ^ wd - 1 = ((2 ^ wd - 1 : Nat) : Int) by
            rw [Int.ofNat_sub (Nat.two_pow_pos wd)]; norm_cast,
          canonU_natCast, Nat.mod_eq_of_lt hmask_lt]
      refine Spec.bind (anch_spec (op := .and) (w := ws) (b := .k (2 ^ wd - 1))
        (xv := xv) (yv := BitVec.ofNat ws (2 ^ wd - 1))
        (v := xv &&& BitVec.ofNat ws (2 ^ wd - 1)) hcur hx
        (show (Opnd.k (2 ^ wd - 1)).Below st.nregs from trivial)
        (fun _ h => h) (fun s _ => hmask_rep s) fun _ _ => rfl)
        fun o st1 _ => Spec.ret fun s hp => ⟨o, rfl, ?_⟩
      have htr := trunc_rep hok.2 hp
      have heq : (xv &&& BitVec.ofNat ws (2 ^ wd - 1)).setWidth wd = IntSpec.resize wd xv := by
        apply BitVec.eq_of_toNat_eq
        simp only [IntSpec.resize, BitVec.toNat_setWidth, BitVec.toNat_and, hmask_val,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
      rwa [heq] at htr
    · exact Spec.ret fun s hp => ⟨x, rfl, trunc_rep hok.2 hp⟩
  case bitcast =>
    subst hok
    simp only [beq_self_eq_true, ite_true]
    exact Spec.ret fun s hp => ⟨x, rfl, by rw [IntSpec.resize, BitVec.setWidth_eq]; exact hp⟩

/-! ### Conditions -/

theorem beq_toNat {w : Nat} (x y : BitVec w) : ((x.toNat : Int) == y.toNat) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => BitVec.eq_of_toNat_eq (by omega), fun e => by rw [e]⟩

theorem read_rep {p : Pred} {w : Nat} {s : Regs} {a : Opnd} {v : BitVec w}
    (h : Rep w s (normK p.signed w a) v) :
    p.read w ((normK p.signed w a).ir s) = if p.signed then v.toInt else (v.toNat : Int) := by
  unfold Pred.read
  split
  · rw [canonS_congr (h.trans (canonU_nat v).symm), canonS_nat]
  · exact h

/-- The condition `cond` builds for `icmp p a b` is the IR's comparison of the values the
operands represent. -/
theorem cmp_eval {p : ICmp} {w : Nat} {x y : Opnd} {xv yv : BitVec w} {s : Regs}
    (hx : Rep w s x xv) (hy : Rep w s y yv) :
    (Cond.cmp (predOf p) w (normK (predOf p).signed w x) (normK (predOf p).signed w y)).eval s =
      IntSpec.icmp p xv yv := by
  have ex := read_rep (p := predOf p) (normK_rep.mpr hx)
  have ey := read_rep (p := predOf p) (normK_rep.mpr hy)
  simp only [Cond.eval, ex, ey]
  cases p <;> simp only [predOf, Pred.signed, Pred.holds, IntSpec.icmp, Bool.false_eq_true,
    ite_true, ite_false, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, decide_eq_decide]
  all_goals first | omega | (simp only [bne, beq_toNat])

/-- `nz w o`, the condition of an `i1` (or wider) value: the value is not zero. -/
theorem nz_eval {w : Nat} {o : Opnd} {v : BitVec w} {s : Regs} (h : Rep w s o v) :
    (nz w o).eval s = (v != 0) := by
  have e : canonU w ((Opnd.k 0).ir s) = 0 := by simp [Opnd.ir, canonU]
  simp only [nz, Cond.eval, Pred.read, Pred.signed, Bool.false_eq_true, ite_false, Pred.holds,
    e, show canonU w (o.ir s) = v.toNat from h]
  have := beq_toNat v 0#w
  rw [BitVec.toNat_ofNat, Nat.zero_mod] at this
  simp only [bne, Int.natCast_zero] at this ⊢; rw [this]; rfl

/-! ### `select` -/

/-- `select` of two integers: the result represents the operand the IR's condition `b` picks,
when the model's condition `c` evaluates to `b`. -/
theorem selectRV_int {c : Cond} {w w' : Nat} {x y : Opnd} {xv yv : BitVec w} {b : Bool}
    {st : LS} (hcur : st.cur < st.blocks.size) (hx : x.Below st.nregs) (hy : y.Below st.nregs) :
    Spec (selectRV c (.int w x) (.int w' y)) st
      (fun s => Rep w s x xv ∧ Rep w s y yv ∧ c.eval s = b)
      fun r s => ∃ o, r = .int w o ∧ Rep w s o (if b then xv else yv) := by
  have gen : Spec (do let d ← newReg; emit (.select d c x y); pure (RV.int w (.r d))) st
      (fun s => Rep w s x xv ∧ Rep w s y yv ∧ c.eval s = b)
      fun r s => ∃ o, r = .int w o ∧ Rep w s o (if b then xv else yv) := by
    intro o st' h
    simp_lm at h
    obtain ⟨rfl, rfl⟩ := h
    refine new_one hcur rfl rfl rfl fun s hs hp => ⟨0, _, rfl, ⟨_, rfl, ?_⟩⟩
    rw [Rep, ir_new hs, hp.2.2]
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true]
    · exact hp.2.1
    · exact hp.1
  cases x <;> cases y <;> dsimp only [selectRV]
  case k.k u v =>
    split
    · next he =>
      simp only [beq_iff_eq] at he; subst he
      exact Spec.ret fun s hp => ⟨_, rfl, by cases b <;> simp only [ite_true, ite_false,
        Bool.false_eq_true] <;> first | exact hp.1 | exact hp.2.1⟩
    · exact gen
  all_goals exact gen

/-- `select` of two pointers into the same buffer: the offset the IR's condition picks. -/
theorem selectRV_ptr {c : Cond} {r : Nat} {x y : Opnd} {xv yv : BitVec 64} {b : Bool}
    {st : LS} (hcur : st.cur < st.blocks.size) :
    Spec (selectRV c (.ptr (some r) x) (.ptr (some r) y)) st
      (fun s => Rep 64 s x xv ∧ Rep 64 s y yv ∧ c.eval s = b)
      fun rv s => ∃ o, rv = .ptr (some r) o ∧ Rep 64 s o (if b then xv else yv) := by
  dsimp only [selectRV]
  simp only [Option.isSome_some, beq_self_eq_true, Bool.true_and, ite_true]
  intro o st' h
  simp_lm at h
  obtain ⟨rfl, rfl⟩ := h
  refine new_one hcur rfl rfl rfl fun s hs hp => ⟨0, _, rfl, ⟨_, rfl, ?_⟩⟩
  rw [Rep, ir_new hs, hp.2.2]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · exact hp.2.1
  · exact hp.1

/-! ### `min` / `max` calls -/

/-- The IR's value of a `min`/`max` call `minmax?` recognises (`llvm.smin.*`, `air.min.s.*`,
...): `IntSpec.smin`, ... (`Sem.IntVProof.llvm_smin`, `air_min`, ...). -/
def minmaxBV {w : Nat} : AOp → BitVec w → BitVec w → BitVec w
  | .smin => IntSpec.smin | .umin => IntSpec.umin | .smax => IntSpec.smax
  | _ => IntSpec.umax

theorem minmax_cases {callee : String} {op : AOp} (h : minmax? callee = some op) :
    op = .smin ∨ op = .umin ∨ op = .smax ∨ op = .umax := by
  unfold minmax? at h
  repeat' split at h
  all_goals (cases h; try simp)

theorem minmax_spec {callee : String} {op : AOp} {w : Nat} {x y : Opnd} {xv yv : BitVec w}
    {st : LS} (h : minmax? callee = some op) (hcur : st.cur < st.blocks.size)
    (hx : x.Below st.nregs) (hy : y.Below st.nregs) :
    Spec (anch op w x y) st (fun s => Rep w s x xv ∧ Rep w s y yv)
      fun o s => Rep w s o (minmaxBV op xv yv) :=
  anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2) fun _ _ => by
    rcases minmax_cases h with rfl | rfl | rfl | rfl <;> rfl

/-! ### `getelementptr` -/

/-- Operand `o` represents the IR index `b` of width `w` (`Layout`'s `(width, bits)` form). -/
def IdxRep (w : Nat) (s : Regs) (o : Opnd) (b : UInt64) : Prop :=
  canonU w (o.ir s) = ((b &&& mask w).toNat : Int)

theorem idx_lt {w : Nat} (hw : w ≤ 64) (b : UInt64) : (b &&& mask w).toNat < 2 ^ w := by
  rw [Int.toNat_and_mask hw]; exact Nat.mod_lt _ (Nat.two_pow_pos w)

/-- `sextIdx` is the signed value of the low `w` bits. -/
theorem sextIdx_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (b : UInt64) :
    sextIdx w b = canonS w ((b &&& mask w).toNat : Int) := by
  have hl := idx_lt hw b
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  have hs := pw_succ u
  have hp : pw u = ((2 ^ u : Nat) : Int) := pw_nat u
  have hp1 : pw (u + 1) = ((2 ^ (u + 1) : Nat) : Int) := pw_nat (u + 1)
  unfold sextIdx canonS
  simp only [Nat.add_sub_cancel]
  generalize (b &&& mask (u + 1)).toNat = n at hl ⊢
  have e : (n : Int) % pw (u + 1) = n := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [e]
  by_cases hc : n ≥ 2 ^ u
  · have : ¬ (n : Int) < pw u := by omega
    simp only [this, ite_false, hc, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, and_self,
      ite_true, hp1]
    push_cast; rfl
  · have : (n : Int) < pw u := by omega
    simp only [this, ite_true, hc, and_false, ite_false]

/-- The 64-bit offset term of an index: its sign extension (none at 64 bits) modulo `2^64`. -/
theorem idx_term {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {s : Regs} {o : Opnd} {b : UInt64}
    (h : IdxRep w s o b) :
    canonU 64 (if w < 64 then canonS w (o.ir s) else o.ir s) = canonU 64 (sextIdx w b) := by
  rw [sextIdx_eq h0 hw]
  have hl := idx_lt hw b
  split
  · rw [canonS_congr (w := w) (h.trans (canonU_eq (Int.natCast_nonneg _)
      (by rw [pw_nat]; exact Int.ofNat_lt.mpr hl)).symm)]
  · obtain rfl : w = 64 := by omega
    rw [canonU_canonS, h, canonU_eq (Int.natCast_nonneg _)
      (by rw [pw_nat]; exact Int.ofNat_lt.mpr hl)]

theorem ring_out {op : ROp} {a b o : Opnd} {st st' : LS} (h : (ring op a b).run st = .ok (o, st'))
    (ha : a.Below st.nregs) (hb : b.Below st.nregs) : o.Below st'.nregs ∧ st.nregs ≤ st'.nregs := by
  unfold ring at h
  cases a <;> cases b <;> simp_lm at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [Opnd.Below]

theorem sextO_out {w : Nat} {a o : Opnd} {st st' : LS} (h : (sextO w a).run st = .ok (o, st'))
    (ha : a.Below st.nregs) : o.Below st'.nregs ∧ st.nregs ≤ st'.nregs := by
  unfold sextO at h
  cases a with
  | k => simp_lm at h; obtain ⟨rfl, rfl⟩ := h; simp [Opnd.Below]
  | r r =>
    simp_lm at h
    split at h <;> simp_lm at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [Opnd.Below]

/-- `val` lowers the GEP index `iv` to an operand representing the IR index `(w, b)`; a constant
index is that value. -/
def ValIdx (val : Value → LM RV) (iv : Value) (w : Nat) (b : UInt64) : Prop :=
  0 < w ∧ w ≤ 64 ∧
  (∀ st : LS, st.cur < st.blocks.size → Spec (val iv) st (fun _ => True)
    fun r s => ∀ w' o, r = .int w' o → w' = w ∧ IdxRep w s o b) ∧
  (∀ st : LS, Below (val iv) st fun r n => ∀ w' o, r = .int w' o → w' = w ∧ o.Below n) ∧
  (∀ t k, iv = .int t k → (b &&& mask w).toNat = k.toNat)

/-- The current block survives a step. -/
theorem Spec.cur {α : Type} {m : LM α} {st st' : LS} {o : α} {P : Regs → Prop}
    {Q : α → Regs → Prop} (h : Spec m st P Q) (hr : m.run st = .ok (o, st'))
    (hcur : st.cur < st.blocks.size) : st'.cur < st'.blocks.size ∧ st.nregs ≤ st'.nregs := by
  obtain ⟨_, he, _⟩ := h o st' hr
  rw [he.cur, he.size]; exact ⟨hcur, he.nregs⟩

theorem sext64_spec {w : Nat} {x : Opnd} {b : UInt64} {st : LS} {F : Regs → Prop}
    (h0 : 0 < w) (hw : w ≤ 64) (hcur : st.cur < st.blocks.size) (hx : x.Below st.nregs)
    (hF : Stable st.nregs F) :
    Spec (sext64 w x) st (fun s => IdxRep w s x b ∧ F s)
      fun x' s => canonU 64 (x'.ir s) = canonU 64 (sextIdx w b) ∧ F s := by
  unfold sext64
  split
  · next hlt =>
    refine ((sextO_spec (w := w) hcur hx).frame (F := fun s => IdxRep w s x b ∧ F s)
      fun s s' hp hf => ⟨by rw [IdxRep, hf.ir hx]; exact hp.1, hF s s' hp.2 hf⟩).imp
      (fun s h => ⟨trivial, h⟩) fun _ _ _ _ _ h => ⟨?_, h.2.2⟩
    rw [h.1, ← idx_term h0 hw h.2.1]; simp [hlt]
  · next hlt =>
    exact Spec.ret fun s h => ⟨by rw [← idx_term h0 hw h.1]; simp [hlt], h.2⟩

theorem sext64_out {w : Nat} {x o : Opnd} {st st' : LS} (h : (sext64 w x).run st = .ok (o, st'))
    (hx : x.Below st.nregs) : o.Below st'.nregs ∧ st.nregs ≤ st'.nregs := by
  unfold sext64 at h
  split at h
  · exact sextO_out h hx
  · simp_lm at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hx, Nat.le_refl _⟩

theorem scaleBy_spec {size : Nat} {x : Opnd} {X : Int} {st : LS} {F : Regs → Prop}
    (hcur : st.cur < st.blocks.size) (hx : x.Below st.nregs) (hF : Stable st.nregs F) :
    Spec (scaleBy size x) st (fun s => canonU 64 (x.ir s) = canonU 64 X ∧ F s)
      fun x' s => canonU 64 (x'.ir s) = canonU 64 (X * size) ∧ F s := by
  unfold scaleBy
  split
  · next h1 =>
    simp only [beq_iff_eq] at h1; subst h1
    exact Spec.ret fun s h => ⟨by simpa using h.1, h.2⟩
  · refine ((ring_spec (op := .mul) (b := .k size) hcur hx trivial).frame
      (F := fun s => canonU 64 (x.ir s) = canonU 64 X ∧ F s)
      fun s s' hp hf => ⟨by rw [hf.ir hx]; exact hp.1, hF s s' hp.2 hf⟩).imp
      (fun s h => ⟨trivial, h⟩) fun _ _ _ _ _ h => ⟨?_, h.2.2⟩
    rw [h.1.1, ROp.f, Opnd.ir, canonU_mul, h.2.1, ← canonU_mul]

theorem scaleBy_out {size : Nat} {x o : Opnd} {st st' : LS}
    (h : (scaleBy size x).run st = .ok (o, st')) (hx : x.Below st.nregs) :
    o.Below st'.nregs ∧ st.nregs ≤ st'.nregs := by
  unfold scaleBy at h
  split at h
  · simp_lm at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hx, Nat.le_refl _⟩
  · exact ring_out h hx trivial

/-- One GEP index: `off + sext(index) * size`. -/
theorem gepScale_spec {val : Value → LM RV} {iv : Value} {w : Nat} {b : UInt64} {size : Nat}
    {off : Opnd} {A : Int} {st : LS} (hv : ValIdx val iv w b) (hcur : st.cur < st.blocks.size)
    (hoff : off.Below st.nregs) :
    Spec (gepScale val iv size off) st (fun s => canonU 64 (off.ir s) = canonU 64 A)
      fun r s => ∀ o, r = some o → canonU 64 (o.ir s) = canonU 64 (A + sextIdx w b * size) := by
  obtain ⟨h0, hw, hspec, hbelow, -⟩ := hv
  have stOff : ∀ n, st.nregs ≤ n → Stable n fun s => canonU 64 (off.ir s) = canonU 64 A :=
    fun n hn s s' hp hf => by
      show canonU 64 (off.ir s') = _; rw [hf.ir (hoff.mono hn)]; exact hp
  unfold gepScale
  refine Spec.bind (((hspec st hcur).frame (stOff _ (Nat.le_refl _))).imp
    (fun _ h => ⟨trivial, h⟩) fun _ _ _ _ _ h => h) fun r st1 hr1 => ?_
  obtain ⟨hc1, hn1⟩ := (hspec st hcur).cur hr1 hcur
  cases r
  case int w' x =>
    obtain ⟨rfl, hx1⟩ := hbelow st _ st1 hr1 w' x rfl
    simp only [map_eq_pure_bind, Bind.bindLeft, bind_assoc]
    refine Spec.bind (sext64_spec (b := b) h0 hw hc1 hx1 (stOff _ hn1) |>.imp
      (fun s h => ⟨(h.1 w' x rfl).2, h.2⟩) fun _ _ _ _ _ h => h) fun x2 st2 hr2 => ?_
    obtain ⟨hx2, hn2⟩ := sext64_out hr2 hx1
    have hc2 := (sext64_spec (b := b) (F := fun _ => True) h0 hw hc1 hx1 (stable_true _)).cur hr2 hc1
    refine Spec.bind (scaleBy_spec (size := size) hc2.1 hx2 (stOff _ (by omega))) fun x3 st3 hr3 => ?_
    obtain ⟨hx3, hn3⟩ := scaleBy_out hr3 hx2
    have hc3 := (scaleBy_spec (size := size) (X := 0) (F := fun _ => True) hc2.1 hx2
      (stable_true _)).cur hr3 hc2.1
    have hoff3 : off.Below st3.nregs := hoff.mono (by omega)
    have fr := (ring_spec (op := .add) hc3.1 hoff3 hx3).frame
      (F := fun s => canonU 64 (x3.ir s) = canonU 64 (sextIdx w' b * size) ∧
        canonU 64 (off.ir s) = canonU 64 A) fun s s' hp hf =>
        ⟨by rw [hf.ir hx3]; exact hp.1, by rw [hf.ir hoff3]; exact hp.2⟩
    refine Spec.bind (fr.imp (fun s h => ⟨trivial, h⟩) fun _ _ _ _ _ h => h)
      fun y _ _ => Spec.ret fun s h o ho => ?_
    cases ho
    rw [h.1.1, ROp.f, canonU_add, h.2.1, h.2.2, ← canonU_add]
  all_goals exact Spec.ret fun _ _ o h => by cases h

theorem bind_ok {α β : Type} {m : LM α} {f : α → LM β} {st st' : LS} {o : β}
    (h : (m >>= f).run st = .ok (o, st')) :
    ∃ a st1, m.run st = .ok (a, st1) ∧ (f a).run st1 = .ok (o, st') := by
  rw [StateT.run_bind] at h
  cases hm : m.run st with
  | error e => rw [hm] at h; cases h
  | ok p => obtain ⟨a, st1⟩ := p; rw [hm] at h; exact ⟨a, st1, rfl, h⟩

theorem pure_ok {α : Type} {a o : α} {st st' : LS} (h : (pure a : LM α).run st = .ok (o, st')) :
    o = a ∧ st' = st := by
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem gepScale_out {val : Value → LM RV} {iv : Value} {w : Nat} {b : UInt64} {size : Nat}
    {off : Opnd} {st st' : LS} {r : Option Opnd} (hv : ValIdx val iv w b)
    (hcur : st.cur < st.blocks.size) (hoff : off.Below st.nregs)
    (h : (gepScale val iv size off).run st = .ok (r, st')) :
    (∀ o, r = some o → o.Below st'.nregs) ∧ st'.cur < st'.blocks.size ∧ st.nregs ≤ st'.nregs := by
  have hs := gepScale_spec (size := size) (A := 0) hv hcur hoff
  have hc := hs.cur h hcur
  refine ⟨fun o ho => ?_, hc⟩
  subst ho
  unfold gepScale at h
  obtain ⟨r1, st1, hr1, h⟩ := bind_ok h
  have hn1 := ((hv.2.2.1 st hcur).cur hr1 hcur).2
  cases r1
  case int w' x =>
    obtain ⟨-, hx1⟩ := hv.2.2.2.1 st _ st1 hr1 w' x rfl
    simp only [map_eq_pure_bind, Bind.bindLeft, bind_assoc] at h
    obtain ⟨x2, st2, hr2, h⟩ := bind_ok h
    obtain ⟨hx2, hn2⟩ := sext64_out hr2 hx1
    obtain ⟨x3, st3, hr3, h⟩ := bind_ok h
    obtain ⟨hx3, hn3⟩ := scaleBy_out hr3 hx2
    obtain ⟨y, st4, hr4, h⟩ := bind_ok h
    obtain ⟨hy, -⟩ := ring_out hr4 (hoff.mono (by omega)) hx3
    obtain ⟨e, rfl⟩ := pure_ok h
    cases e; exact hy
  all_goals (obtain ⟨e, -⟩ := pure_ok h; cases e)

theorem info_ok {e : Env} {t : Ty} {i : Info} (h : e.L.info t = .ok i) :
    info e t = .ok (i.size, i.align, i.alloc) := by
  simp [info, layoutErr, h, bind, Except.bind, pure, Except.pure]

theorem fieldOffset_ok {e : Env} {fs : List Ty} {p : Bool} {k o : Nat} {offs : List Nat}
    (h : e.L.fieldOffsets fs p = .ok offs) (ho : fieldOffset e fs p k = .ok o) :
    o = offs.getD k 0 := by
  simp only [fieldOffset, layoutErr, h, bind, Except.bind] at ho
  split at ho
  · next o' he => cases ho; simp [List.getD, he]
  · cases ho

theorem spec_lift_err {α β : Type} {msg : String} {f : α → LM β} {st : LS} {P : Regs → Prop}
    {Q : β → Regs → Prop} : Spec (lift (.error msg) >>= f) st P Q := by
  intro o st' h; cases h

theorem spec_lift_ok {α β : Type} {a : α} {f : α → LM β} {st : LS} {P : Regs → Prop}
    {Q : β → Regs → Prop} (h : Spec (f a) st P Q) : Spec (lift (.ok a) >>= f) st P Q := by
  simpa [lift] using h

theorem exc_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {g : β}
    (h : (x >>= f) = .ok g) : ∃ a, x = .ok a ∧ f a = .ok g := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem exc_pure_ok {ε α : Type} {a g : α} (h : (pure a : Except ε α) = .ok g) : g = a := by
  cases h; rfl

/-- Each GEP index value and the IR index `(width, bits)` it stands for. -/
def IdxArgs (val : Value → LM RV) : List Value → List (Nat × UInt64) → Prop
  | [], [] => True
  | iv :: idx, (w, b) :: bits => ValIdx val iv w b ∧ IdxArgs val idx bits
  | _, _ => False

/-- The indices after the first of a GEP (`gepIdx`): the operand represents the IR offset so
far plus `Layout.gepRest`, modulo `2^64`. -/
theorem gepIdx_spec {e : Env} {val : Value → LM RV} (hL : ∀ t, e.L.resolve t = e.m.resolve t) :
    ∀ {idx : List Value} {bits : List (Nat × UInt64)}, IdxArgs val idx bits →
      ∀ {fuel : Nat} {t : Ty} {off : Opnd} {A g : Int} {st : LS},
        e.L.gepRest fuel t bits = .ok g → st.cur < st.blocks.size → off.Below st.nregs →
        Spec (gepIdx e val t idx off) st (fun s => canonU 64 (off.ir s) = canonU 64 A)
          fun r s => ∀ o, r = some o → canonU 64 (o.ir s) = canonU 64 (A + g) := by
  intro idx
  induction idx with
  | nil =>
    intro bits hb fuel t off A g st hg _ _
    cases bits <;> simp only [IdxArgs] at hb
    cases fuel <;> simp only [Layout.gepRest, pure, Except.pure, Except.ok.injEq] at hg <;>
      subst hg <;> exact Spec.ret fun s h o ho => by cases ho; simpa using h
  | cons iv idx ih =>
    intro bits hb fuel t off A g st hg hcur hoff
    cases bits with
    | nil => simp [IdxArgs] at hb
    | cons wb bits =>
    obtain ⟨w, b⟩ := wb
    obtain ⟨hv, hb⟩ := hb
    cases fuel with
    | zero => simp [Layout.gepRest] at hg
    | succ fuel =>
    simp only [Layout.gepRest, hL t] at hg
    simp only [gepIdx]
    generalize e.m.resolve t = rt at hg ⊢
    cases rt <;> dsimp only at hg ⊢
    case struct fs packed =>
      split at hg
      · next f hf =>
        obtain ⟨offs, hoffs, hg⟩ := exc_bind_ok hg
        obtain ⟨g', hg', hg⟩ := exc_bind_ok hg
        have hg := exc_pure_ok hg
        subst hg
        cases iv
        case int ty k =>
          have hk := hv.2.2.2.2 ty k rfl
          rw [hk] at hf
          simp only []
          cases hfo : fieldOffset e fs packed k.toNat with
          | error => exact spec_lift_err
          | ok fo =>
            refine spec_lift_ok ?_
            have hfo' := fieldOffset_ok hoffs hfo
            have fr := (ring_spec (op := .add) (b := .k fo) hcur hoff trivial).frame
              (F := fun s => canonU 64 (off.ir s) = canonU 64 A)
              fun s s' hp hf => by show canonU 64 (off.ir s') = _; rw [hf.ir hoff]; exact hp
            refine Spec.bind (fr.imp (fun _ h => ⟨trivial, h⟩) fun _ _ _ _ _ h => h)
              fun o1 st1 hr1 => ?_
            obtain ⟨ho1, hn1⟩ := ring_out hr1 hoff trivial
            have hc1 := ((ring_spec (op := .add) (b := .k fo) hcur hoff trivial).cur hr1 hcur).1
            have hfk : fs[k.toNat]! = f := by simp [getElem!_def, hf]
            rw [hfk]
            refine (ih hb hg' hc1 ho1 (A := A + fo)).imp (fun s h => ?_) fun _ _ _ _ _ h => ?_
            · rw [h.1.1, ROp.f, canonU_add, h.2, ← canonU_add]; rfl
            · intro o ho; rw [h o ho, hfo', hk, Int.add_assoc]
        all_goals exact spec_throw _ _ _ _
      · cases hg
    case arr n et =>
      obtain ⟨i, hi, hg⟩ := exc_bind_ok hg
      obtain ⟨g', hg', hg⟩ := exc_bind_ok hg
      have hg := exc_pure_ok hg
      subst hg
      rw [info_ok hi]
      refine spec_lift_ok (Spec.bind (gepScale_spec (size := i.alloc) (A := A) hv hcur hoff)
        fun r st1 hr1 => ?_)
      obtain ⟨hb1, hc1, -⟩ := gepScale_out hv hcur hoff hr1
      cases r with
      | none => exact Spec.ret fun _ _ o ho => by cases ho
      | some o1 =>
        refine (ih hb hg' hc1 (hb1 o1 rfl) (A := A + sextIdx w b * i.alloc)).imp
          (fun s h => h o1 rfl) fun _ _ _ _ _ h => ?_
        intro o ho; rw [h o ho, Int.add_assoc]
    case vec n et =>
      split at hg
      · cases hg
      · obtain ⟨i, hi, hg⟩ := exc_bind_ok hg
        obtain ⟨g', hg', hg⟩ := exc_bind_ok hg
        have hg := exc_pure_ok hg
        subst hg
        rw [info_ok hi]
        refine spec_lift_ok (Spec.bind (gepScale_spec (size := i.size) (A := A) hv hcur hoff)
          fun r st1 hr1 => ?_)
        obtain ⟨hb1, hc1, -⟩ := gepScale_out hv hcur hoff hr1
        cases r with
        | none => exact Spec.ret fun _ _ o ho => by cases ho
        | some o1 =>
          refine (ih hb hg' hc1 (hb1 o1 rfl) (A := A + sextIdx w b * i.size)).imp
            (fun s h => h o1 rfl) fun _ _ _ _ _ h => ?_
          intro o ho; rw [h o ho, Int.add_assoc]
    all_goals cases hg

/-- `val` lowers the GEP base to a pointer whose offset represents `B` (modulo `2^64`). -/
def ValPtr (val : Value → LM RV) (base : Value) (B : Int) : Prop :=
  (∀ st : LS, st.cur < st.blocks.size → Spec (val base) st (fun _ => True)
    fun r s => ∀ rt o, r = .ptr rt o → canonU 64 (o.ir s) = canonU 64 B) ∧
  (∀ st : LS, Below (val base) st fun r n => ∀ rt o, r = .ptr rt o → o.Below n)

/-- `getelementptr src, base, idx...`: a pointer into a kernel buffer that the lowering returns
has the base offset plus `Layout.gepOffset` (the IR's offset), modulo `2^64`. -/
theorem gepWith_spec {e : Env} {val : Value → LM RV} {src : Ty} {base : Value}
    {idx : List Value} {bits : List (Nat × UInt64)} {B g : Int} {st : LS}
    (hL : ∀ t, e.L.resolve t = e.m.resolve t) (hbase : ValPtr val base B)
    (hidx : IdxArgs val idx bits) (hg : e.L.gepOffset src bits = .ok g)
    (hcur : st.cur < st.blocks.size) :
    Spec (gepWith e val src base idx) st (fun _ => True)
      fun r s => ∀ i o, r = .ptr (some i) o → canonU 64 (o.ir s) = canonU 64 (B + g) := by
  unfold gepWith
  refine Spec.bind (hbase.1 st hcur) fun r st1 hr1 => ?_
  have hc1 := ((hbase.1 st hcur).cur hr1 hcur).1
  cases r
  case ptr root off =>
    have hoff := hbase.2 st _ st1 hr1 root off rfl
    simp only []
    cases idx with
    | nil =>
      cases bits <;> simp only [IdxArgs] at hidx
      simp only [Layout.gepOffset, pure, Except.pure, Except.ok.injEq] at hg
      subst hg
      exact Spec.ret fun s h i o ho => by cases ho; simpa using h _ _ rfl
    | cons iv rest =>
      cases bits with
      | nil => simp [IdxArgs] at hidx
      | cons wb bits =>
      obtain ⟨w, b⟩ := wb
      obtain ⟨hv, hrest⟩ := hidx
      simp only [Layout.gepOffset] at hg
      obtain ⟨i, hi, hg⟩ := exc_bind_ok hg
      obtain ⟨g', hg', hg⟩ := exc_bind_ok hg
      have hg := exc_pure_ok hg
      subst hg
      rw [info_ok hi]
      refine spec_lift_ok (Spec.bind ((gepScale_spec (size := i.alloc) (A := B) hv hc1 hoff).imp
        (fun s h => h root off rfl) fun _ _ _ _ _ h => h) fun r2 st2 hr2 => ?_)
      obtain ⟨hb2, hc2, -⟩ := gepScale_out hv hc1 hoff hr2
      cases r2 with
      | none => exact Spec.ret fun _ _ _ _ ho => by cases ho
      | some o2 =>
        simp only []
        refine Spec.bind ((gepIdx_spec hL hrest hg' hc2 (hb2 o2 rfl)
          (A := B + sextIdx w b * i.alloc)).imp (fun s h => h o2 rfl) fun _ _ _ _ _ h => h)
          fun r3 _ _ => ?_
        cases r3 with
        | none => exact Spec.ret fun _ _ _ _ ho => by cases ho
        | some o3 =>
          exact Spec.ret fun s h _ o ho => by
            cases ho; rw [h o3 rfl, Int.add_assoc]
  all_goals exact Spec.ret fun _ _ _ _ ho => by cases ho

/-- The lowering's layout (`Layout.ofModule`) resolves named types as the module does. -/
theorem ofModule_resolve (m : Module) (t : Ty) : (Layout.ofModule m).resolve t = m.resolve t := by
  have h : ∀ (parts : List String) (L : Layout), L.types = m.types →
      (parts.foldl (fun L part =>
        match part.toList with
        | c :: rest =>
          if (c == 'i' || c == 'v') && rest.contains ':' then
            match (String.ofList rest).splitOn ":" with
            | b :: a :: _ =>
              match b.toNat?, a.toNat? with
              | some b, some a =>
                if c == 'i' then { L with intAlign := setAlign L.intAlign b (max 1 (a / 8)) }
                else { L with vecAlign := setAlign L.vecAlign b (max 1 (a / 8)) }
              | _, _ => L
            | _ => L
          else L
        | [] => L) L).types = m.types := by
    intro parts
    induction parts with
    | nil => intro L h; exact h
    | cons p ps ih =>
      intro L h
      apply ih
      simp only []
      split
      · split
        · split
          · split
            · split <;> exact h
            · exact h
          · exact h
        · exact h
      · exact h
  have ht : (Layout.ofModule m).types = m.types := h _ { types := m.types } rfl
  cases t <;> simp only [Layout.resolve, Module.resolve, ht]

/-! ### Phi moves -/

theorem foldMoves_get {s : Regs} {d : Nat} :
    ∀ (ms : List (Nat × Opnd)) (acc : Regs), acc.size = s.size → d < s.size →
      (ms.foldl (fun acc m => acc.put m.1 (m.2.ir s, m.2.ex s)) acc).get d =
        match (ms.filter (·.1 == d)).getLast? with
        | some (_, o) => (o.ir s, o.ex s)
        | none => acc.get d := by
  intro ms
  induction ms with
  | nil => intro acc _ _; rfl
  | cons m ms ih =>
    intro acc hs hd
    rw [List.foldl_cons, ih _ (by simp [hs]) hd]
    by_cases hm : m.1 = d
    · subst hm
      simp only [List.filter_cons, beq_self_eq_true, ite_true]
      cases hl : (ms.filter (·.1 == m.1)).getLast? with
      | some x => simp [List.getLast?_cons, hl]
      | none =>
        simp only [List.getLast?_cons, hl, Option.getD_none]
        rw [Regs.get_put]; simp [hs, hd]
    · simp only [List.filter_cons, beq_iff_eq, hm, ite_false]
      split
      · rfl
      · rw [Regs.get_put]; simp [hm]

/-- Phi moves are parallel: after `applyMoves`, a destination holds its source's value before
the moves (destinations are distinct, as phi registers are). -/
theorem applyMoves_get {s : Regs} {ms : List (Nat × Opnd)} (hnd : (ms.map (·.1)).Nodup)
    {d : Nat} {o : Opnd} (hm : (d, o) ∈ ms) (hd : d < s.size) :
    (applyMoves s ms).get d = (o.ir s, o.ex s) := by
  unfold applyMoves
  rw [foldMoves_get ms s rfl hd]
  have : ms.filter (·.1 == d) = [(d, o)] := by
    induction ms with
    | nil => cases hm
    | cons m ms ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp only [List.filter_cons, beq_self_eq_true, ite_true, List.cons.injEq, true_and]
        apply List.filter_eq_nil_iff.mpr
        intro x hx; simp only [beq_iff_eq]
        intro e; exact hnd.1 (by rw [← e]; exact List.mem_map_of_mem (f := (·.1)) hx)
      · have hne : m.1 ≠ d := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hm')
        simp only [List.filter_cons, beq_iff_eq, hne, ite_false]
        exact ih hnd.2 hm'
  rw [this]; rfl

/-- A register no move writes keeps its value. -/
theorem applyMoves_other {s : Regs} {ms : List (Nat × Opnd)} {d : Nat}
    (hm : d ∉ ms.map (·.1)) (hd : d < s.size) : (applyMoves s ms).get d = s.get d := by
  unfold applyMoves
  rw [foldMoves_get ms s rfl hd]
  have : ms.filter (·.1 == d) = [] := List.filter_eq_nil_iff.mpr fun x hx e =>
    hm ((beq_iff_eq.mp e) ▸ List.mem_map_of_mem hx)
  rw [this]; rfl

end AIRLean.Overflow
