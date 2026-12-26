import AIRLean.Overflow.LowerProof
import AIRLean.Sem.Int
import AIRLean.IR.EvalDomain
import AIRLean.IR.ProofUtil

/-!
# Soundness of casts, conditions, `select`, `min`/`max`, GEP, and phi moves (`Overflow/LowerSpec`)

Completes the lowering proofs alongside `Overflow/LowerProof.lean`, reusing
`AIRLean.IR.EvalDomain.planGep_gepOffset` for multi-index GEP soundness and
`AIRLean.IR.Lower.classifyIntrinsic` for `minmax?`.
-/

namespace AIRLean.Overflow
open AIRLean.IR AIRLean.Sem

local macro "simp_lm" " at " h:ident : tactic => `(tactic| simp only [isData, freshData, newReg,
  emit, StateT.run, bind, StateT.bind, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify,
  MonadState.modifyGet, pure, StateT.pure, Except.pure, Except.bind, get, getThe, MonadStateOf.get,
  StateT.get, Except.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, dataVal,
  MonadStateOf.set, StateT.set, set] at $h:ident)

/-! ### Spec combinators & root preservation -/

theorem resolveRoot_mixed_stays_none (roots : Std.HashMap String (Option Nat)) (n : String)
    (fallback : Option Nat) (h : roots.get? n = some none) :
    resolveRoot roots n fallback = none := by simp only [resolveRoot, h]

theorem Spec.ret {α : Type} {a : α} {st : LS} {P : Regs → Prop} {Q : α → Regs → Prop}
    (h : ∀ s, P s → Q a s) : Spec (pure a : LM α) st P Q := by
  intro o st' hr; simp_lm at hr; obtain ⟨rfl, rfl⟩ := hr
  exact ⟨[], Emits.refl _, fun s _ hp => ⟨s, .nil, Frame.refl _ _, h s hp⟩⟩

def Stable (n : Nat) (P : Regs → Prop) : Prop := ∀ s s', P s → Frame n s s' → P s'

theorem stable_rep {n w : Nat} {a : Opnd} {v : BitVec w} (ha : a.Below n) :
    Stable n fun s => Rep w s a v := fun _ _ hp hf => frame_rep hf ha hp

theorem stable_true (n : Nat) : Stable n fun _ => True := fun _ _ _ _ => trivial

theorem Spec.frame {α : Type} {m : LM α} {st : LS} {P F : Regs → Prop} {Q : α → Regs → Prop}
    (h : Spec m st P Q) (hF : Stable st.nregs F) :
    Spec m st (fun s => P s ∧ F s) fun o s => Q o s ∧ F s :=
  h.imp (fun _ hp => hp.1) fun _ s s' hp hf hq => ⟨hq, hF s s' hp.2 hf⟩

def Below {α : Type} (m : LM α) (st : LS) (B : α → Nat → Prop) : Prop :=
  ∀ o st', m.run st = .ok (o, st') → B o st'.nregs

theorem Spec.cur {α : Type} {m : LM α} {st st' : LS} {o : α} {P : Regs → Prop}
    {Q : α → Regs → Prop} (h : Spec m st P Q) (hr : m.run st = .ok (o, st'))
    (hcur : st.cur < st.blocks.size) : st'.cur < st'.blocks.size ∧ st.nregs ≤ st'.nregs := by
  obtain ⟨_, he, _⟩ := h o st' hr; rw [he.cur, he.size]; exact ⟨hcur, he.nregs⟩

theorem bind_ok {α β : Type} {m : LM α} {f : α → LM β} {st st' : LS} {o : β}
    (h : (m >>= f).run st = .ok (o, st')) :
    ∃ a st1, m.run st = .ok (a, st1) ∧ (f a).run st1 = .ok (o, st') := by
  rw [StateT.run_bind] at h
  cases hm : m.run st with
  | error => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem pure_ok {α : Type} {a o : α} {st st' : LS} (h : (pure a : LM α).run st = .ok (o, st')) :
    o = a ∧ st' = st := by simp_lm at h; exact ⟨h.1.symm, h.2.symm⟩

/-! ### Opaque values & operands -/

def DataFits (w : Nat) (v : BitVec w) : Prop :=
  w ≤ 40 ∨ (-2 ^ 40 ≤ v.toInt ∧ v.toInt ≤ 2 ^ 40 - 1)

theorem srcRange_rep {w : Nat} {v : BitVec w} (hv : DataFits w v) :
    ∃ h : Int, (srcRange w true false).1 ≤ h ∧ h ≤ (srcRange w true false).2 ∧ canonU w h = v.toNat := by
  have fs := full_s v
  by_cases h1 : w = 1
  · subst h1; have := v.isLt; refine ⟨v.toNat, ?_, ?_, canonU_nat v⟩ <;> simp [srcRange] <;> omega
  · have hr : srcRange w true false = if w > 40 then (-2 ^ 40, 2 ^ 40 - 1)
        else (-2 ^ (w - 1), 2 ^ (w - 1) - 1) := by simp [srcRange, h1]
    refine ⟨v.toInt, ?_, ?_, canonU_toInt v⟩ <;> rw [hr] <;> split <;>
      rcases hv with hv | hv <;> first | omega | (simp only; omega)

theorem dataVal_spec {w : Nat} {v : BitVec w} {st : LS} (hcur : st.cur < st.blocks.size)
    (hv : DataFits w v) : Spec (dataVal w) st (fun _ => True) fun o s => Rep w s o v := by
  intro o st' h; simp_lm at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨x, hlo, hhi, hx⟩ := srcRange_rep hv
  refine new_one hcur rfl rfl rfl fun s hs _ => ⟨x, (x, x), by simp only [execIns, hlo, hhi, and_self, ite_true], ?_⟩
  show canonU w ((Opnd.r st.nregs).ir (s.put st.nregs (x, x))) = _; rw [ir_new hs]; exact hx

theorem value_int {e : Env} {t : Ty} {v : Int} {w : Nat} {st : LS} (hb : bitsOf e.m t = some w) :
    Spec (value e (.int t v)) st (fun _ => True) fun r s =>
      ∀ w' o, r = .int w' o → w' = w ∧ o = .k v ∧ Rep w s o (BitVec.ofInt w v) := by
  simp only [value, valueFuel, valueF, hb]
  exact Spec.ret fun s _ w' o h => by
    cases h; refine ⟨rfl, rfl, ?_⟩
    rw [Rep, Opnd.ir, BitVec.toNat_ofInt]; unfold canonU; rw [pw_nat]; push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide))))]

theorem value_undef {e : Env} {t : Ty} {w : Nat} {v : BitVec w} {st : LS}
    (hcur : st.cur < st.blocks.size) (ht : e.m.resolve t = .int w) (hv : DataFits w v) :
    Spec (value e (.undef t)) st (fun _ => True) (fun r s => ∀ w' o, r = .int w' o → Rep w s o v) ∧
      Spec (value e (.poison t)) st (fun _ => True) (fun r s => ∀ w' o, r = .int w' o → Rep w s o v) := by
  constructor <;> simp only [value, valueFuel, valueF, buildOfTy, ht] <;>
    exact Spec.bind (dataVal_spec hcur hv) fun o _ _ => Spec.ret fun s h w' o' e => by cases e; exact h

/-! ### Casts -/

def CastOK (op : CastOp) (ws wd : Nat) : Prop :=
  match op with
  | .zext => ws ≤ wd | .sext => 0 < ws ∧ ws ≤ wd | .trunc => 0 < wd ∧ wd ≤ ws | .bitcast => wd = ws
  | _ => False

def castBV (op : CastOp) (wd : Nat) {ws : Nat} (x : BitVec ws) : BitVec wd :=
  match op with | .sext => IntSpec.sext wd x | _ => IntSpec.resize wd x

theorem canonU_mod_le {a b : Nat} (h : a ≤ b) (x : Int) : canonU a (canonU b x) = canonU a x := by
  have hd : pw a ∣ pw b := by rw [pw_nat, pw_nat]; exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)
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
      (fun _ h => ⟨trivial, h⟩) fun _ _ _ _ _ h => h) fun o _ _ => Spec.ret fun s hp => ⟨o, rfl, ?_⟩
    have hlt : xv.toNat < 2 ^ wd := Nat.lt_of_lt_of_le xv.isLt (Nat.pow_le_pow_right (by decide) hok)
    rw [Rep, hp.1, show canonU ws (x.ir s) = xv.toNat from hp.2, IntSpec.resize, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hlt]
    exact canonU_eq (Int.natCast_nonneg _) (by rw [pw_nat]; exact Int.ofNat_lt.mpr hlt)
  case sext =>
    refine Spec.bind (((sextO_spec (w := ws) hcur hx).frame (stable_rep hx)).imp
      (fun _ h => ⟨trivial, h⟩) fun _ _ _ _ _ h => h) fun o _ _ => Spec.ret fun s hp => ⟨o, rfl, ?_⟩
    rw [Rep, hp.1, canonS_congr (hp.2.trans (canonU_nat xv).symm), canonS_nat, IntSpec.sext,
      ← canonU_toInt, BitVec.toInt_signExtend_of_le hok.2]
  case trunc =>
    split
    · have hlt : 2 ^ wd - 1 < 2 ^ ws :=
        Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos wd) (by decide)) (Nat.pow_le_pow_right (by decide) hok.2)
      have hmv : (BitVec.ofNat ws (2 ^ wd - 1)).toNat = 2 ^ wd - 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      refine Spec.bind (anch_spec (op := .and) (w := ws) (b := .k (2 ^ wd - 1))
        (xv := xv) (yv := BitVec.ofNat ws (2 ^ wd - 1)) (v := xv &&& BitVec.ofNat ws (2 ^ wd - 1))
        hcur hx trivial (fun _ h => h) (fun s _ => by
          rw [Rep, Opnd.ir, hmv, show (2 : Int) ^ wd - 1 = ((2 ^ wd - 1 : Nat) : Int) by
            rw [Int.ofNat_sub (Nat.two_pow_pos wd)]; norm_cast, canonU_natCast, Nat.mod_eq_of_lt hlt])
        fun _ _ => rfl) fun o _ _ => Spec.ret fun s hp => ⟨o, rfl, ?_⟩
      have htr := trunc_rep hok.2 hp
      rwa [show (xv &&& BitVec.ofNat ws (2 ^ wd - 1)).setWidth wd = IntSpec.resize wd xv from
        BitVec.eq_of_toNat_eq (by
          simp only [IntSpec.resize, BitVec.toNat_setWidth, BitVec.toNat_and, hmv,
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod])] at htr
    · exact Spec.ret fun s hp => ⟨x, rfl, trunc_rep hok.2 hp⟩
  case bitcast =>
    subst hok; simp only [beq_self_eq_true, ite_true]
    exact Spec.ret fun s hp => ⟨x, rfl, by rw [IntSpec.resize, BitVec.setWidth_eq]; exact hp⟩

/-! ### Conditions, `select`, and `min`/`max` -/

theorem beq_toNat {w : Nat} (x y : BitVec w) : ((x.toNat : Int) == y.toNat) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => BitVec.eq_of_toNat_eq (by omega), fun e => by rw [e]⟩

theorem read_rep {p : Pred} {w : Nat} {s : Regs} {a : Opnd} {v : BitVec w}
    (h : Rep w s (normK p.signed w a) v) :
    p.read w ((normK p.signed w a).ir s) = if p.signed then v.toInt else (v.toNat : Int) := by
  unfold Pred.read; split
  · rw [canonS_congr (h.trans (canonU_nat v).symm), canonS_nat]
  · exact h

theorem cmp_eval {p : ICmp} {w : Nat} {x y : Opnd} {xv yv : BitVec w} {s : Regs}
    (hx : Rep w s x xv) (hy : Rep w s y yv) :
    (Cond.cmp (predOf p) w (normK (predOf p).signed w x) (normK (predOf p).signed w y)).eval s =
      IntSpec.icmp p xv yv := by
  simp only [Cond.eval, read_rep (p := predOf p) (normK_rep.mpr hx), read_rep (p := predOf p) (normK_rep.mpr hy)]
  cases p <;> simp only [predOf, Pred.signed, Pred.holds, IntSpec.icmp, Bool.false_eq_true,
    ite_true, ite_false, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, decide_eq_decide]
  all_goals first | omega | (simp only [bne, beq_toNat])

theorem nz_eval {w : Nat} {o : Opnd} {v : BitVec w} {s : Regs} (h : Rep w s o v) :
    (nz w o).eval s = (v != 0) := by
  have e : canonU w ((Opnd.k 0).ir s) = 0 := by simp [Opnd.ir, canonU]
  simp only [nz, Cond.eval, Pred.read, Pred.signed, Bool.false_eq_true, ite_false, Pred.holds, e,
    show canonU w (o.ir s) = v.toNat from h]
  have := beq_toNat v 0#w; rw [BitVec.toNat_ofNat, Nat.zero_mod] at this
  simp only [bne, Int.natCast_zero] at this ⊢; rw [this]; rfl

private theorem select_emit_spec {c : Cond} {w : Nat} {x y : Opnd} {xv yv : BitVec w} {b : Bool}
    {st : LS} (mk : Opnd → RV) (hcur : st.cur < st.blocks.size) :
    Spec (do let d ← newReg; emit (.select d c x y); pure (mk (.r d))) st
      (fun s => Rep w s x xv ∧ Rep w s y yv ∧ c.eval s = b)
      fun r s => ∃ o, r = mk o ∧ Rep w s o (if b then xv else yv) := by
  intro o st' h; simp_lm at h; obtain ⟨rfl, rfl⟩ := h
  refine new_one hcur rfl rfl rfl fun s hs hp => ⟨0, _, rfl, ⟨_, rfl, ?_⟩⟩
  rw [Rep, ir_new hs, hp.2.2]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · exact hp.2.1
  · exact hp.1

theorem selectRV_int {c : Cond} {w w' : Nat} {x y : Opnd} {xv yv : BitVec w} {b : Bool}
    {st : LS} (hcur : st.cur < st.blocks.size) (hx : x.Below st.nregs) (hy : y.Below st.nregs) :
    Spec (selectRV c (.int w x) (.int w' y)) st
      (fun s => Rep w s x xv ∧ Rep w s y yv ∧ c.eval s = b)
      fun r s => ∃ o, r = .int w o ∧ Rep w s o (if b then xv else yv) := by
  cases x <;> cases y <;> dsimp only [selectRV]
  case k.k u v =>
    split
    · next he =>
      simp only [beq_iff_eq] at he; subst he
      exact Spec.ret fun s hp => ⟨_, rfl, by cases b <;> simp [hp.1, hp.2.1]⟩
    · exact select_emit_spec (RV.int w) hcur
  all_goals exact select_emit_spec (RV.int w) hcur

theorem selectRV_ptr {c : Cond} {r : Nat} {x y : Opnd} {xv yv : BitVec 64} {b : Bool}
    {st : LS} (hcur : st.cur < st.blocks.size) :
    Spec (selectRV c (.ptr (some r) x) (.ptr (some r) y)) st
      (fun s => Rep 64 s x xv ∧ Rep 64 s y yv ∧ c.eval s = b)
      fun rv s => ∃ o, rv = .ptr (some r) o ∧ Rep 64 s o (if b then xv else yv) := by
  dsimp only [selectRV]; simp only [Option.isSome_some, beq_self_eq_true, Bool.true_and, ite_true]
  exact select_emit_spec (RV.ptr (some r)) hcur

def minmaxBV {w : Nat} : AOp → BitVec w → BitVec w → BitVec w
  | .smin => IntSpec.smin | .umin => IntSpec.umin | .smax => IntSpec.smax | _ => IntSpec.umax

theorem minmax_cases {callee : String} {op : AOp} (h : minmax? callee = some op) :
    op = .smin ∨ op = .umin ∨ op = .smax ∨ op = .umax := by
  unfold minmax? at h; split at h <;> cases h <;> simp

theorem minmax_spec {callee : String} {op : AOp} {w : Nat} {x y : Opnd} {xv yv : BitVec w}
    {st : LS} (h : minmax? callee = some op) (hcur : st.cur < st.blocks.size)
    (hx : x.Below st.nregs) (hy : y.Below st.nregs) :
    Spec (anch op w x y) st (fun s => Rep w s x xv ∧ Rep w s y yv) fun o s => Rep w s o (minmaxBV op xv yv) :=
  anch_spec hcur hx hy (fun _ h => h.1) (fun _ h => h.2) fun _ _ => by
    rcases minmax_cases h with rfl | rfl | rfl | rfl <;> rfl

/-! ### `getelementptr` via `AIRLean.IR.EvalDomain.planGep_gepOffset` -/

def IdxRep (w : Nat) (s : Regs) (o : Opnd) (b : UInt64) : Prop :=
  canonU w (o.ir s) = ((b &&& mask w).toNat : Int)

theorem idx_lt {w : Nat} (hw : w ≤ 64) (b : UInt64) : (b &&& mask w).toNat < 2 ^ w := by
  rw [Int.toNat_and_mask hw]; exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem sextIdx_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (b : UInt64) :
    sextIdx w b = canonS w ((b &&& mask w).toNat : Int) := by
  have hl := idx_lt hw b
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  have hs := pw_succ u; have hp := pw_nat u; have hp1 := pw_nat (u + 1)
  unfold sextIdx canonS; simp only [Nat.add_sub_cancel]
  generalize (b &&& mask (u + 1)).toNat = n at hl ⊢
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  by_cases hc : n ≥ 2 ^ u
  · simp only [show ¬ (n : Int) < pw u by omega, ite_false, hc, ne_eq, Nat.add_one_ne_zero,
      not_false_eq_true, and_self, ite_true, hp1]; push_cast; rfl
  · simp only [show (n : Int) < pw u by omega, ite_true, hc, and_false, ite_false]

theorem idx_term {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {s : Regs} {o : Opnd} {b : UInt64}
    (h : IdxRep w s o b) :
    canonU 64 (if w < 64 then canonS w (o.ir s) else o.ir s) = canonU 64 (sextIdx w b) := by
  rw [sextIdx_eq h0 hw]; have hl := idx_lt hw b; split
  · rw [canonS_congr (w := w) (h.trans (canonU_eq (Int.natCast_nonneg _)
      (by rw [pw_nat]; exact Int.ofNat_lt.mpr hl)).symm)]
  · obtain rfl : w = 64 := by omega
    rw [canonU_canonS, h, canonU_eq (Int.natCast_nonneg _) (by rw [pw_nat]; exact Int.ofNat_lt.mpr hl)]

theorem ring_out {op : ROp} {a b o : Opnd} {st st' : LS} (h : (ring op a b).run st = .ok (o, st'))
    (ha : a.Below st.nregs) (hb : b.Below st.nregs) : o.Below st'.nregs ∧ st.nregs ≤ st'.nregs := by
  unfold ring at h; cases a <;> cases b <;> simp_lm at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [Opnd.Below]

theorem sextO_out {w : Nat} {a o : Opnd} {st st' : LS} (h : (sextO w a).run st = .ok (o, st'))
    (ha : a.Below st.nregs) : o.Below st'.nregs ∧ st.nregs ≤ st'.nregs := by
  unfold sextO at h
  cases a with
  | k => simp_lm at h; obtain ⟨rfl, rfl⟩ := h; simp [Opnd.Below]
  | r => simp_lm at h; split at h <;> simp_lm at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [Opnd.Below]

def ValIdx (val : Value → LM RV) (iv : Value) (w : Nat) (b : UInt64) : Prop :=
  0 < w ∧ w ≤ 64 ∧
  (∀ st : LS, st.cur < st.blocks.size → Spec (val iv) st (fun _ => True)
    fun r s => ∀ w' o, r = .int w' o → w' = w ∧ IdxRep w s o b) ∧
  (∀ st : LS, Below (val iv) st fun r n => ∀ w' o, r = .int w' o → w' = w ∧ o.Below n) ∧
  (∀ t k, iv = .int t k → (b &&& mask w).toNat = k.toNat)

theorem sext64_spec {w : Nat} {x : Opnd} {b : UInt64} {st : LS} {F : Regs → Prop}
    (h0 : 0 < w) (hw : w ≤ 64) (hcur : st.cur < st.blocks.size) (hx : x.Below st.nregs)
    (hF : Stable st.nregs F) :
    Spec (sext64 w x) st (fun s => IdxRep w s x b ∧ F s)
      fun x' s => canonU 64 (x'.ir s) = canonU 64 (sextIdx w b) ∧ F s := by
  unfold sext64; split
  · next hlt =>
    refine ((sextO_spec (w := w) hcur hx).frame (F := fun s => IdxRep w s x b ∧ F s)
      fun s s' hp hf => ⟨by rw [IdxRep, hf.ir hx]; exact hp.1, hF s s' hp.2 hf⟩).imp
      (fun s h => ⟨trivial, h⟩) fun _ _ _ _ _ h => ⟨by rw [h.1, ← idx_term h0 hw h.2.1]; simp [hlt], h.2.2⟩
  · next hlt => exact Spec.ret fun s h => ⟨by rw [← idx_term h0 hw h.1]; simp [hlt], h.2⟩

theorem sext64_out {w : Nat} {x o : Opnd} {st st' : LS} (h : (sext64 w x).run st = .ok (o, st'))
    (hx : x.Below st.nregs) : o.Below st'.nregs ∧ st.nregs ≤ st'.nregs := by
  unfold sext64 at h; split at h
  · exact sextO_out h hx
  · simp_lm at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hx, Nat.le_refl _⟩

theorem scaleBy_spec {size : Nat} {x : Opnd} {X : Int} {st : LS} {F : Regs → Prop}
    (hcur : st.cur < st.blocks.size) (hx : x.Below st.nregs) (hF : Stable st.nregs F) :
    Spec (scaleBy size x) st (fun s => canonU 64 (x.ir s) = canonU 64 X ∧ F s)
      fun x' s => canonU 64 (x'.ir s) = canonU 64 (X * size) ∧ F s := by
  unfold scaleBy; split
  · next h1 => simp only [beq_iff_eq] at h1; subst h1; exact Spec.ret fun s h => ⟨by simpa using h.1, h.2⟩
  · refine ((ring_spec (op := .mul) (b := .k size) hcur hx trivial).frame
      (F := fun s => canonU 64 (x.ir s) = canonU 64 X ∧ F s)
      fun s s' hp hf => ⟨by rw [hf.ir hx]; exact hp.1, hF s s' hp.2 hf⟩).imp
      (fun s h => ⟨trivial, h⟩) fun _ _ _ _ _ h =>
        ⟨by rw [h.1.1, ROp.f, Opnd.ir, canonU_mul, h.2.1, ← canonU_mul], h.2.2⟩

theorem scaleBy_out {size : Nat} {x o : Opnd} {st st' : LS}
    (h : (scaleBy size x).run st = .ok (o, st')) (hx : x.Below st.nregs) :
    o.Below st'.nregs ∧ st.nregs ≤ st'.nregs := by
  unfold scaleBy at h; split at h
  · simp_lm at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hx, Nat.le_refl _⟩
  · exact ring_out h hx trivial

theorem gepScale_spec {val : Value → LM RV} {iv : Value} {w : Nat} {b : UInt64} {size : Nat}
    {off : Opnd} {A : Int} {st : LS} (hv : ValIdx val iv w b) (hcur : st.cur < st.blocks.size)
    (hoff : off.Below st.nregs) :
    Spec (gepScale val iv size off) st (fun s => canonU 64 (off.ir s) = canonU 64 A)
      fun r s => ∀ o, r = some o → canonU 64 (o.ir s) = canonU 64 (A + sextIdx w b * size) := by
  obtain ⟨h0, hw, hspec, hbelow, -⟩ := hv
  have stOff : ∀ n, st.nregs ≤ n → Stable n fun s => canonU 64 (off.ir s) = canonU 64 A :=
    fun n hn s s' hp hf => by show canonU 64 (off.ir s') = _; rw [hf.ir (hoff.mono hn)]; exact hp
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
      fun y _ _ => Spec.ret fun s h o ho => by
        cases ho; rw [h.1.1, ROp.f, canonU_add, h.2.1, h.2.2, ← canonU_add]
  all_goals exact Spec.ret fun _ _ o h => by cases h

theorem gepScale_out {val : Value → LM RV} {iv : Value} {w : Nat} {b : UInt64} {size : Nat}
    {off : Opnd} {st st' : LS} {r : Option Opnd} (hv : ValIdx val iv w b)
    (hcur : st.cur < st.blocks.size) (hoff : off.Below st.nregs)
    (h : (gepScale val iv size off).run st = .ok (r, st')) :
    (∀ o, r = some o → o.Below st'.nregs) ∧ st'.cur < st'.blocks.size ∧ st.nregs ≤ st'.nregs := by
  have hc := (gepScale_spec (size := size) (A := 0) hv hcur hoff).cur h hcur
  refine ⟨fun o ho => ?_, hc⟩; subst ho; unfold gepScale at h
  obtain ⟨r1, st1, hr1, h⟩ := bind_ok h
  have hn1 := ((hv.2.2.1 st hcur).cur hr1 hcur).2
  cases r1
  case int w' x =>
    obtain ⟨-, hx1⟩ := hv.2.2.2.1 st _ st1 hr1 w' x rfl
    simp only [map_eq_pure_bind, Bind.bindLeft, bind_assoc] at h
    obtain ⟨x2, st2, hr2, h⟩ := bind_ok h; obtain ⟨hx2, hn2⟩ := sext64_out hr2 hx1
    obtain ⟨x3, st3, hr3, h⟩ := bind_ok h; obtain ⟨hx3, hn3⟩ := scaleBy_out hr3 hx2
    obtain ⟨y, st4, hr4, h⟩ := bind_ok h; obtain ⟨hy, -⟩ := ring_out hr4 (hoff.mono (by omega)) hx3
    obtain ⟨e, rfl⟩ := pure_ok h; cases e; exact hy
  all_goals (obtain ⟨e, -⟩ := pure_ok h; cases e)

def IdxArgs (val : Value → LM RV) : List Value → List (Nat × UInt64) → Prop
  | [], [] => True
  | iv :: idx, (w, b) :: bits => ValIdx val iv w b ∧ IdxArgs val idx bits
  | _, _ => False

private theorem idxArgs_len {val : Value → LM RV} :
    ∀ {idx : List Value} {bits : List (Nat × UInt64)}, IdxArgs val idx bits → idx.length = bits.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (idxArgs_len h)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem idxArgs_get {val : Value → LM RV} :
    ∀ {idx : List Value} {bits : List (Nat × UInt64)}, IdxArgs val idx bits →
      ∀ pos w b, bits[pos]? = some (w, b) →
        ValIdx val (idx.getD pos (.undef .void)) w b ∧
        ∀ k, constIdxOf idx pos = some k → 0 ≤ k → k = ((b &&& mask w).toNat : Int)
  | [], [], _, _, _, _, h => by simp at h
  | iv :: idx, (w, b) :: bits, ⟨hv, htl⟩, 0, w', b', h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hv, fun k hc hk => ?_⟩
    unfold constIdxOf at hc; simp only [List.getElem?_cons_zero] at hc
    cases iv with
    | int _ k' => simp only [Option.some.injEq] at hc; subst hc; have := hv.2.2.2.2 _ k' rfl; omega
    | _ => cases hc
  | _ :: idx, _ :: bits, ⟨_, htl⟩, pos + 1, w', b', h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [List.getD, constIdxOf] using idxArgs_get htl pos w' b' h
  | [], _ :: _, h, _, _, _, _ => False.elim h
  | _ :: _, [], h, _, _, _, _ => False.elim h

private theorem planGepRest_const_agree (L : Layout) (c1 c2 : Nat → Option Int)
    (hagree : ∀ p k, c1 p = some k → 0 ≤ k → c2 p = some k) :
    ∀ fuel rem curTy pos res,
      IR.EvalDomain.planGepRest L fuel rem curTy pos c1 = .ok res →
      IR.EvalDomain.planGepRest L fuel rem curTy pos c2 = .ok res
  | _, 0, _, _, _, h => by simpa [IR.EvalDomain.planGepRest] using h
  | 0, _ + 1, _, _, _, h => by cases h
  | fuel + 1, rem + 1, curTy, pos, res, h => by
    unfold IR.EvalDomain.planGepRest at h ⊢
    cases hres : L.resolve curTy with
    | struct fs packed =>
      rw [hres] at h; dsimp only at h ⊢
      cases hc1 : c1 pos with
      | none => rw [hc1] at h; cases h
      | some k =>
        rw [hc1] at h
        by_cases hk : k < 0
        · simp [hk] at h
        · rw [hagree pos k hc1 (by omega)]
          simp only [hk, ↓reduceIte] at h ⊢
          cases hfk : fs[k.toNat]? with
          | none => rw [hfk] at h; cases h
          | some f =>
            rw [hfk] at h; dsimp only at h ⊢
            obtain ⟨offs, hoffs, hrest⟩ := IR.ProofUtil.except_bind_ok.mp h
            obtain ⟨r', hr', hmk⟩ := IR.ProofUtil.except_bind_ok.mp hrest
            rw [hoffs]; simp only [bind, Except.bind, planGepRest_const_agree L c1 c2 hagree fuel rem f (pos + 1) r' hr', hmk]
    | arr _ e =>
      rw [hres] at h; dsimp only at h ⊢
      obtain ⟨ie, hie, hrest⟩ := IR.ProofUtil.except_bind_ok.mp h
      obtain ⟨r', hr', hmk⟩ := IR.ProofUtil.except_bind_ok.mp hrest
      rw [hie]; simp only [bind, Except.bind, planGepRest_const_agree L c1 c2 hagree fuel rem e (pos + 1) r' hr', hmk]
    | vec _ e =>
      rw [hres] at h; dsimp only at h ⊢
      cases hre : L.resolve e <;> simp only [hre] at h ⊢
      all_goals try cases h
      all_goals
        (try split at h; · cases h)
        try dsimp only at h ⊢
        obtain ⟨ie, hie, hrest⟩ := IR.ProofUtil.except_bind_ok.mp h
        obtain ⟨r', hr', hmk⟩ := IR.ProofUtil.except_bind_ok.mp hrest
        rw [hie]; simp only [bind, Except.bind, planGepRest_const_agree L c1 c2 hagree fuel rem e (pos + 1) r' hr', hmk]
    | _ => rw [hres] at h; cases h

private theorem planGep_const_agree (L : Layout) (src : Ty) (n : Nat) (c1 c2 : Nat → Option Int)
    (hagree : ∀ p k, c1 p = some k → 0 ≤ k → c2 p = some k) {res}
    (h : IR.EvalDomain.planGep L src n c1 = .ok res) :
    IR.EvalDomain.planGep L src n c2 = .ok res := by
  cases n with
  | zero => exact h
  | succ rem =>
    unfold IR.EvalDomain.planGep at h ⊢
    obtain ⟨i0, hi0, hrest⟩ := IR.ProofUtil.except_bind_ok.mp h
    obtain ⟨r', hr', hmk⟩ := IR.ProofUtil.except_bind_ok.mp hrest
    rw [hi0]; simp only [bind, Except.bind, planGepRest_const_agree L c1 c2 hagree layoutFuel rem src 1 r' hr', hmk]

private theorem evalGepFromM_spec {val : Value → LM RV} {idx : List Value} {bits : List (Nat × UInt64)}
    (hidx : IdxArgs val idx bits) :
    ∀ (steps : List (Nat × IR.EvalDomain.GepStep)) {acc : Option Opnd} {A D : Int} {st : LS},
      IR.EvalDomain.evalGepFromM IR.EvalDomain.concreteGepDomain
        (fun pos => match bits[pos]? with | some wb => .ok wb | none => .error (.unsupported "oob"))
        A steps = .ok D →
      st.cur < st.blocks.size → (∀ o, acc = some o → o.Below st.nregs) →
      Spec (IR.EvalDomain.evalGepFromM (gepDomain val) (fun pos => pure (idx.getD pos (.undef .void)))
          acc steps) st
        (fun s => ∀ o, acc = some o → canonU 64 (o.ir s) = canonU 64 A)
        (fun r s => ∀ o, r = some o → canonU 64 (o.ir s) = canonU 64 D)
  | [], _, _, _, _, hd, _, _ => by
    simp only [IR.EvalDomain.evalGepFromM, pure, Except.pure, Except.ok.injEq] at hd; subst hd
    exact Spec.ret fun _ h => h
  | (pos, step) :: rest, acc, A, D, st, hd, hcur, hacc => by
    unfold IR.EvalDomain.evalGepFromM at hd ⊢
    cases step with
    | structField fo =>
      simp only [IR.EvalDomain.concreteGepDomain, bind, Except.bind, pure, Except.pure] at hd
      cases acc with
      | none =>
        simp only [gepDomain, pure_bind]
        exact (evalGepFromM_spec hidx rest hd hcur (fun _ h => by cases h)).imp
          (fun _ _ _ h => by cases h) fun _ _ _ _ _ h => h
      | some off =>
        simp only [gepDomain, map_eq_pure_bind, bind_assoc]
        have hoff := hacc off rfl
        have fr := (ring_spec (op := .add) (b := .k fo) hcur hoff trivial).frame
          (F := fun s => canonU 64 (off.ir s) = canonU 64 A)
          fun s s' hp hf => by show canonU 64 (off.ir s') = _; rw [hf.ir hoff]; exact hp
        refine Spec.bind (fr.imp (fun _ h => ⟨trivial, h off rfl⟩) fun _ _ _ _ _ h => h) fun o1 st1 hr1 => ?_
        obtain ⟨ho1, -⟩ := ring_out hr1 hoff trivial
        have hc1 := ((ring_spec (op := .add) (b := .k fo) hcur hoff trivial).cur hr1 hcur).1
        simp only [pure_bind]
        exact (evalGepFromM_spec hidx rest hd hc1 (fun o ho => by cases ho; exact ho1)).imp
          (fun s h o ho => by cases ho; rw [h.1.1, ROp.f, canonU_add, h.2, ← canonU_add]; rfl)
          fun _ _ _ _ _ h => h
    | baseStride sz | seqStride sz =>
      simp only [IR.EvalDomain.concreteGepDomain, bind, Except.bind, pure, Except.pure] at hd
      cases hb : bits[pos]? with
      | none => rw [hb] at hd; cases hd
      | some wb =>
        obtain ⟨w, b⟩ := wb; rw [hb] at hd
        have hv := (idxArgs_get hidx pos w b hb).1
        simp only [pure_bind]
        cases acc with
        | none =>
          simp only [gepDomain, pure_bind]
          exact (evalGepFromM_spec hidx rest hd hcur (fun _ h => by cases h)).imp
            (fun _ _ _ h => by cases h) fun _ _ _ _ _ h => h
        | some off =>
          simp only [gepDomain]
          have hoff := hacc off rfl
          refine Spec.bind ((gepScale_spec (size := sz) (A := A) hv hcur hoff).imp
            (fun _ h => h off rfl) fun _ _ _ _ _ h => h) fun r1 st1 hr1 => ?_
          obtain ⟨hb1, hc1, -⟩ := gepScale_out hv hcur hoff hr1
          exact evalGepFromM_spec hidx rest hd hc1 hb1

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
  let _ := hL
  unfold gepWith
  refine Spec.bind (hbase.1 st hcur) fun r st1 hr1 => ?_
  have hc1 := ((hbase.1 st hcur).cur hr1 hcur).1
  cases r
  case ptr root off =>
    have hoff := hbase.2 st _ st1 hr1 root off rfl
    unfold gepOff
    cases hp : IR.EvalDomain.planGep e.L src idx.length (constIdxOf idx) with
    | error msg =>
      simp only [lift]; intro o st' hr; cases hr
    | ok p =>
      obtain ⟨steps, finalTy⟩ := p
      simp only [lift, pure_bind]
      let c2 : Nat → Option Int := fun pos =>
        match bits[pos]? with | some (w, b) => some ((b &&& mask w).toNat : Int) | none => none
      let cIdxAt : Nat → Sem.R (Nat × UInt64) := fun pos =>
        match bits[pos]? with | some wb => .ok wb | none => .error (.unsupported "oob")
      have hlen := idxArgs_len hidx
      have hp2 : IR.EvalDomain.planGep e.L src bits.length c2 = .ok (steps, finalTy) := by
        rw [← hlen]
        refine planGep_const_agree e.L src idx.length (constIdxOf idx) c2 (fun pos k hc hk => ?_) hp
        have hlt : pos < idx.length := by
          unfold constIdxOf at hc
          cases hg' : idx[pos]? with
          | none => rw [hg'] at hc; cases hc
          | some _ => exact (List.getElem?_eq_some_iff.mp hg').1
        have hltb : pos < bits.length := hlen ▸ hlt
        have hwb : bits[pos]? = some bits[pos] := List.getElem?_eq_getElem hltb
        rcases hpair : bits[pos] with ⟨w, b⟩
        rw [hpair] at hwb
        have heq := (idxArgs_get hidx pos w b hwb).2 k hc hk
        simp only [c2, hwb, heq]
      have hgep := IR.EvalDomain.planGep_gepOffset e.L src bits c2
        (fun pos w b hwb => by simp [c2, hwb]) cIdxAt (fun pos wb hwb => by simp [cIdxAt, hwb]) hp2
      rw [hg] at hgep
      have hshift : ∀ (ss : List (Nat × IR.EvalDomain.GepStep)) (x y d : Int),
          IR.EvalDomain.evalGepFromM IR.EvalDomain.concreteGepDomain cIdxAt x ss = .ok d →
          IR.EvalDomain.evalGepFromM IR.EvalDomain.concreteGepDomain cIdxAt (y + x) ss = .ok (y + d) := by
        intro ss; induction ss with
        | nil =>
          intro x y d h; simp only [IR.EvalDomain.evalGepFromM, pure, Except.pure, Except.ok.injEq] at h ⊢; omega
        | cons stp rest ih =>
          intro x y d h; rcases stp with ⟨pos, s⟩
          unfold IR.EvalDomain.evalGepFromM at h ⊢
          cases s with
          | structField fo =>
            simp only [IR.EvalDomain.concreteGepDomain, bind, Except.bind, pure, Except.pure] at h ⊢
            rw [Int.add_assoc]; exact ih _ y d h
          | baseStride sz | seqStride sz =>
            simp only [IR.EvalDomain.concreteGepDomain, bind, Except.bind, pure, Except.pure] at h ⊢
            cases hc' : cIdxAt pos with
            | error e => rw [hc'] at h; cases h
            | ok wb => rw [hc'] at h; dsimp only at h ⊢; rw [Int.add_assoc]; exact ih _ y d h
      have hD : IR.EvalDomain.evalGepFromM IR.EvalDomain.concreteGepDomain cIdxAt B steps = .ok (B + g) := by
        have h0 : IR.EvalDomain.evalGepFromM IR.EvalDomain.concreteGepDomain cIdxAt 0 steps = .ok g := hgep
        simpa [Int.add_zero] using hshift steps 0 B g h0
      refine Spec.bind ((evalGepFromM_spec hidx steps hD hc1 (fun o ho => by cases ho; exact hoff)).imp
        (fun s h o ho => by cases ho; exact h root off rfl) fun _ _ _ _ _ h => h) fun r2 _ _ => ?_
      cases r2 with
      | none => exact Spec.ret fun _ _ _ _ ho => by cases ho
      | some o2 => exact Spec.ret fun s h _ o ho => by cases ho; exact h o2 rfl
  all_goals exact Spec.ret fun _ _ _ _ ho => by cases ho

/-! ### Phi moves -/

theorem foldMoves_get {s : Regs} {d : Nat} :
    ∀ (ms : List (Nat × Opnd)) (acc : Regs), acc.size = s.size → d < s.size →
      (ms.foldl (fun acc m => acc.put m.1 (m.2.ir s, m.2.ex s)) acc).get d =
        match (ms.filter (·.1 == d)).getLast? with
        | some (_, o) => (o.ir s, o.ex s)
        | none => acc.get d := by
  intro ms; induction ms with
  | nil => intro acc _ _; rfl
  | cons m ms ih =>
    intro acc hs hd
    rw [List.foldl_cons, ih _ (by simp [hs]) hd]
    by_cases hm : m.1 = d
    · subst hm; simp only [List.filter_cons, beq_self_eq_true, ite_true]
      cases hl : (ms.filter (·.1 == m.1)).getLast? with
      | some x => simp [List.getLast?_cons, hl]
      | none => simp only [List.getLast?_cons, hl, Option.getD_none]; rw [Regs.get_put]; simp [hs, hd]
    · simp only [List.filter_cons, beq_iff_eq, hm, ite_false]
      split
      · rfl
      · rw [Regs.get_put]; simp [hm]

theorem applyMoves_get {s : Regs} {ms : List (Nat × Opnd)} (hnd : (ms.map (·.1)).Nodup)
    {d : Nat} {o : Opnd} (hm : (d, o) ∈ ms) (hd : d < s.size) :
    (applyMoves s ms).get d = (o.ir s, o.ex s) := by
  unfold applyMoves; rw [foldMoves_get ms s rfl hd]
  have : ms.filter (·.1 == d) = [(d, o)] := by
    induction ms with
    | nil => cases hm
    | cons m ms ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp only [List.filter_cons, beq_self_eq_true, ite_true, List.cons.injEq, true_and]
        exact List.filter_eq_nil_iff.mpr fun x hx e =>
          hnd.1 ((beq_iff_eq.mp e) ▸ List.mem_map_of_mem (f := (·.1)) hx)
      · have hne : m.1 ≠ d := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hm')
        simp only [List.filter_cons, beq_iff_eq, hne, ite_false]; exact ih hnd.2 hm'
  rw [this]; rfl

theorem applyMoves_other {s : Regs} {ms : List (Nat × Opnd)} {d : Nat}
    (hm : d ∉ ms.map (·.1)) (hd : d < s.size) : (applyMoves s ms).get d = s.get d := by
  unfold applyMoves; rw [foldMoves_get ms s rfl hd]
  have hnil : ms.filter (·.1 == d) = [] := List.filter_eq_nil_iff.mpr fun x hx e =>
    hm ((beq_iff_eq.mp e) ▸ List.mem_map_of_mem hx)
  rw [hnil]; rfl

end AIRLean.Overflow
