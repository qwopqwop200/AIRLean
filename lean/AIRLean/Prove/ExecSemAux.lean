import AIRLean.Prove.FloatBVSem
import AIRLean.Prove.Exec
import AIRLean.Prove.IntObl
import AIRLean.Prove.ProofUtil
import AIRLean.IR.EvalDomain

/-!
# Reasoning about prove mode's step monad

`Wp m s Q`: every successful run of `m : SM α` from `s` extends the state (`SLe`) and satisfies `Q`.
`WpG e m P`: `Good e`-guarded weakest precondition (`∀ s, Wp m s fun a s' => Good e s' → P a`),
composing without manual `SLe.trans` / `Good.mono` threading, and bridging directly to
`AIRLean.IR.EvalDomain.RelEnv.ofBackwardStateExcept`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Prove.ProofUtil
open AIRLean.Sem.Group (Loc)

/-- `s'` extends `s`: a larger DAG, more obligations. -/
structure SLe (s s' : SS) : Prop where
  sub : s.dag.Sub s'.dag
  obl : ∀ x ∈ s.obls, x ∈ s'.obls

theorem SLe.refl (s : SS) : SLe s s := ⟨Dag.Sub.refl _, fun _ h => h⟩
theorem SLe.trans {s s' s'' : SS} (h : SLe s s') (h' : SLe s' s'') : SLe s s'' :=
  ⟨h.sub.trans h'.sub, fun x hx => h'.obl x (h.obl x hx)⟩

/-- Node values and the memories before and after. -/
structure SEnv where
  V : Nat → PBV
  m0 : Loc → UInt8
  mf : Loc → UInt8

/-- The state is consistent with the node values. -/
def Good (e : SEnv) (s : SS) : Prop :=
  s.dag.Cons e.V e.m0 e.mf ∧ ∀ x ∈ s.obls, holds e.V x.1

theorem Good.mono {e : SEnv} {s s' : SS} (h : SLe s s') (g : Good e s') : Good e s :=
  ⟨Dag.Cons.mono h.sub g.1, fun x hx => g.2 x (h.obl x hx)⟩

/-- Every successful run of `m` from `s` extends the state and satisfies `Q`. -/
def Wp {α : Type} (m : SM α) (s : SS) (Q : α → SS → Prop) : Prop :=
  ∀ a s', m.run s = .ok (a, s') → SLe s s' ∧ Q a s'

theorem wp_bind {α β : Type} {x : SM α} {f : α → SM β} {s : SS} {Q : β → SS → Prop}
    (h : Wp x s fun a s1 => Wp (f a) s1 Q) : Wp (x >>= f) s Q := fun _ _ hr => by
  obtain ⟨a, s1, hx, hf⟩ := stateExcept_bind_ok hr
  obtain ⟨h1, h2⟩ := h a s1 hx; obtain ⟨h3, h4⟩ := h2 _ _ hf
  exact ⟨h1.trans h3, h4⟩

theorem wp_pure {α : Type} {a : α} {s : SS} {Q : α → SS → Prop} (h : Q a s) :
    Wp (pure a : SM α) s Q := fun _ _ hr => by
  obtain ⟨rfl, rfl⟩ := stateExcept_pure_ok hr; exact ⟨SLe.refl _, h⟩

theorem wp_throw {α : Type} {e : String} {s : SS} {Q : α → SS → Prop} :
    Wp (throw e : SM α) s Q := fun _ _ hr => (stateExcept_throw_ok hr).elim

theorem wp_unsup {α : Type} {e : String} {s : SS} {Q : α → SS → Prop} :
    Wp (unsup e : SM α) s Q := wp_throw

theorem wp_unlessP {α : Type} {c : Prop} [Decidable c] {m : String} {f : Unit → SM α} {s : SS}
    {Q : α → SS → Prop} (h : c → Wp (f ()) s Q) :
    Wp ((if c then pure () else unsup m) >>= f) s Q :=
  wp_bind (by split; exact wp_pure (h ‹_›); exact wp_unsup)

theorem wp_unless {α : Type} {b : Bool} {m : String} {f : Unit → SM α} {s : SS}
    {Q : α → SS → Prop} (h : b = true → Wp (f ()) s Q) :
    Wp ((if b = true then pure () else unsup m) >>= f) s Q := wp_unlessP h

theorem wp_if_unsupP {α β : Type} {c : Prop} [Decidable c] {m : String} {A : SM α}
    {f : β → SM α} {s : SS} {Q : α → SS → Prop} (h : c → Wp A s Q) :
    Wp (if c then A else (unsup m >>= f)) s Q := by
  split; exact h ‹_›; exact wp_bind wp_unsup

theorem wp_if_unsup {α β : Type} {b : Bool} {m : String} {A : SM α} {f : β → SM α} {s : SS}
    {Q : α → SS → Prop} (h : b = true → Wp A s Q) :
    Wp (if b = true then A else (unsup m >>= f)) s Q := wp_if_unsupP h

theorem wp_cond_unsup {cond p : Bool} {msg : String} {α : Type} {body : SM α} {s : SS}
    {Q : α → SS → Prop} (k : (cond = true → p = true) → Wp body s Q) :
    Wp (if cond = true then (if p = true then body else (unsup msg : SM Unit) >>= fun _ => body) else body) s Q := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact k fun h => nomatch h
  · cases p
    · simp only [↓reduceIte, Bool.false_eq_true]; exact wp_bind wp_unsup
    · simp only [↓reduceIte]; exact k fun _ => rfl

theorem wp_mono {α : Type} {m : SM α} {s : SS} {Q Q' : α → SS → Prop} (h : Wp m s Q)
    (hq : ∀ a s', SLe s s' → Q a s' → Q' a s') : Wp m s Q' := fun a s' hr =>
  let ⟨h1, h2⟩ := h a s' hr; ⟨h1, hq a s' h1 h2⟩

theorem wp_discard {α : Type} {x : SM α} {s : SS} {Q : Unit → SS → Prop}
    (h : Wp x s fun _ s' => Q () s') : Wp (discard x) s Q := fun _ _ hr => by
  simp only [discard, Functor.mapConst, Function.comp, Function.const, StateT.run, StateT.map,
    bind, Except.bind, pure, Except.pure] at hr
  split at hr
  · cases hr
  · rename_i r hx; cases hr; exact h r.1 r.2 hx

theorem liftD_run (f : Dag → Dag × Arg) (s : SS) :
    (liftD f).run s = .ok ((f s.dag).2, { s with dag := (f s.dag).1 }) := rfl

/-! ## `Good`-guarded weakest precondition (`WpG`) & `EvalDomain` bridge -/

/-- State-independent `Good e`-guarded weakest precondition over `SM`: composes without
manual `SLe.trans` / `Good.mono` threading. -/
def WpG (e : SEnv) {α : Type} (m : SM α) (P : α → Prop) : Prop :=
  ∀ s, Wp m s fun a s' => Good e s' → P a

namespace WpG
variable {e : SEnv}

theorem toWp {α : Type} {m : SM α} {P : α → Prop} (h : WpG e m P) {s : SS} {Q : α → SS → Prop}
    (k : ∀ a s', SLe s s' → (Good e s' → P a) → Q a s') : Wp m s Q :=
  wp_mono (h s) k

theorem ofWp {α : Type} {m : SM α} {P : α → Prop}
    (h : ∀ s, Wp m s fun a s' => Good e s' → P a) : WpG e m P := h

theorem pure {α : Type} {a : α} {P : α → Prop} (h : P a) : WpG e (Pure.pure a : SM α) P :=
  fun _ => wp_pure fun _ => h

theorem unsup {α : Type} {msg : String} {P : α → Prop} : WpG e (Prove.unsup msg : SM α) P :=
  fun _ => wp_unsup

theorem mono {α : Type} {m : SM α} {P Q : α → Prop} (h : WpG e m P) (hpq : ∀ a, P a → Q a) :
    WpG e m Q := fun s => wp_mono (h s) fun a _ _ hp g => hpq a (hp g)

theorem seq {α β : Type} {m : SM α} {f : α → SM β} {P : α → Prop} {Q : β → Prop}
    (hm : WpG e m P) (hf : ∀ a, WpG e (f a) fun b => P a → Q b) : WpG e (m >>= f) Q :=
  fun s => wp_bind (wp_mono (hm s) fun a s1 _ hp =>
    wp_mono (hf a s1) fun b _ h2 hq g => hq g (hp (g.mono h2)))

theorem bind {α β : Type} {m : SM α} {f : α → SM β} {P : α → Prop} {R : α → β → Prop} {Q : β → Prop}
    (hm : WpG e m P) (hf : ∀ a, WpG e (f a) (R a)) (himpl : ∀ a b, P a → R a b → Q b) :
    WpG e (m >>= f) Q :=
  hm.seq fun a => (hf a).mono fun b hr hp => himpl a b hp hr

theorem if_unsupP {α β : Type} {c : Prop} [Decidable c] {msg : String} {A : SM α}
    {f : β → SM α} {P : α → Prop} (h : c → WpG e A P) :
    WpG e (if c then A else (Prove.unsup msg >>= f)) P :=
  fun s => wp_if_unsupP fun hc => h hc s

theorem if_unsup {α β : Type} {b : Bool} {msg : String} {A : SM α}
    {f : β → SM α} {P : α → Prop} (h : b = true → WpG e A P) :
    WpG e (if b = true then A else (Prove.unsup msg >>= f)) P :=
  if_unsupP h

instance : Monad (AIRLean.IR.EvalDomain.MonoStateT SLe String) :=
  AIRLean.IR.EvalDomain.MonoStateT.instMonad SLe.refl (fun _ _ _ => SLe.trans)

end WpG

section
variable (e : SEnv)

/-- A DAG constructor with a value lemma. -/
theorem wp_dag {f : Dag → Dag × Arg} {P : Arg → Prop} {s : SS} {Q : Arg → SS → Prop}
    (hf : ∀ d' r, f s.dag = (d', r) → s.dag.Sub d' ∧ (d'.Cons e.V e.m0 e.mf → P r))
    (k : ∀ r s', SLe s s' → (Good e s' → P r) → Q r s') : Wp (liftD f) s Q := fun _ _ hr => by
  rw [liftD_run] at hr; cases hr
  obtain ⟨h1, h2⟩ := hf _ _ rfl
  have hle : SLe s { s with dag := (f s.dag).1 } := ⟨h1, fun _ h => h⟩
  exact ⟨hle, k _ _ hle fun g => h2 g.1⟩

theorem wpg_dag_val {f : Dag → Dag × Arg} {P : (Nat → PBV) → Arg → Prop}
    (hf : ∀ {d d' r}, f d = (d', r) → d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → P V r) :
    WpG e (liftD f) (P e.V) :=
  fun _ => wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := hf h; ⟨h1, h2 e.V e.m0 e.mf⟩) fun _ _ _ hp => hp

theorem wpg_bin {op : Symb.Op} {w : Nat} {a b : Arg} (hn : op ≠ .var) :
    WpG e (bin op w a b) fun r => r.val e.V w = ({ op, w, a, b } : Node).sem 0 (fun _ => 0) e.V :=
  wpg_dag_val e (bin_val hn)

theorem wpg_cmp {op : Symb.Op} {aw : Nat} {a b : Arg} (hn : op ≠ .var) :
    WpG e (cmp op aw a b) fun r =>
      r.val e.V 1 = ({ op, w := 1, aw, a, b } : Node).sem 0 (fun _ => 0) e.V :=
  wpg_dag_val e (cmp_val hn)

theorem wpg_zext {aw w : Nat} {a : Arg} :
    WpG e (zext aw w a) fun r => r.val e.V w = (a.val e.V aw).setWidth w :=
  wpg_dag_val e zext_val

theorem wpg_sext {aw w : Nat} {a : Arg} :
    WpG e (sext aw w a) fun r => r.val e.V w = (a.val e.V aw).signExtend w :=
  wpg_dag_val e sext_val

theorem wpg_extract {aw lo w : Nat} {a : Arg} :
    WpG e (extract aw lo w a) fun r => r.val e.V w = (a.val e.V aw).extractLsb' lo w :=
  wpg_dag_val e extract_val

theorem wpg_ite {w : Nat} {c a b : Arg} :
    WpG e (ite w c a b) fun r =>
      r.val e.V w = bif (c.val e.V 1).getLsbD 0 then a.val e.V w else b.val e.V w :=
  wpg_dag_val e ite_val

theorem wpg_not1 {a : Arg} :
    WpG e (not1 a) fun r => holds e.V r ↔ ¬ holds e.V a :=
  wpg_dag_val e not1_val

theorem wpg_and1 {a b : Arg} :
    WpG e (and1 a b) fun r => holds e.V r ↔ holds e.V a ∧ holds e.V b :=
  wpg_dag_val e and1_val

theorem wpg_eqN {w : Nat} {a b : Arg} :
    WpG e (eqN w a b) fun r => holds e.V r ↔ a.val e.V w = b.val e.V w :=
  wpg_dag_val e eq_val

theorem wpg_opq {o : Opq} {a b c : Arg} :
    WpG e (opq o a b c) fun r =>
      (r.val e.V o.width).toNat = (o.evalA e.V a b c).toNat % 2 ^ o.width :=
  wpg_dag_val e FloatBV.opq_val

theorem holds_imm1 : holds e.V (.imm 1) := by simp [holds, Arg.val]

theorem wpg_oblige {a : Arg} {why : String} : WpG e (oblige a why) fun _ => holds e.V a := by
  intro s; unfold oblige; split
  · exact wp_pure fun _ => holds_imm1 e
  · intro _ _ hr; obtain rfl := stateExcept_modify_ok hr
    exact ⟨⟨Dag.Sub.refl _, fun _ hx => Array.mem_push_of_mem _ hx⟩,
      fun g => g.2 (a, why) (Array.mem_push_self ..)⟩

theorem wp_oblige {a : Arg} {why : String} {s : SS} {Q : Unit → SS → Prop}
    (k : ∀ s', SLe s s' → (Good e s' → holds e.V a) → Q () s') : Wp (oblige a why) s Q :=
  (wpg_oblige e).toWp fun _ => k

end

/-! ## Overflow obligations -/

section Ovf
variable {w : Nat}

theorem toInt_bounds (X : BitVec w) : -2 ^ w ≤ 2 * X.toInt ∧ 2 * X.toInt < 2 ^ w :=
  ⟨BitVec.le_two_mul_toInt, BitVec.two_mul_toInt_lt⟩

theorem bmod_succ {z : Int} (h1 : -2 ^ w ≤ z) (h2 : z < 2 ^ w) : z.bmod (2 ^ (w + 1)) = z := by
  have hpow : ((2 ^ (w + 1) : Nat) : Int) = 2 * 2 ^ w := by rw [Nat.pow_succ]; push_cast; omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem s_ovf_of_exact (R : BitVec w) {z : Int} (he : R.toInt = z) :
    (decide (z ≥ 2 ^ (w - 1)) || decide (z < -2 ^ (w - 1))) = false := by
  have b := toInt_bounds R
  cases w with
  | zero => simp [BitVec.toInt_zero_length] at he; subst he; decide
  | succ v =>
    have eK : (2 : Int) ^ (v + 1) = 2 * 2 ^ v := by rw [Int.pow_succ]; omega
    simp only [Nat.add_sub_cancel, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

/-- The `nsw` obligation of `add`: no signed overflow, the sum is exact. -/
theorem sadd_exact (X Y : BitVec w)
    (h : X.signExtend (w + 1) + Y.signExtend (w + 1) = (X + Y).signExtend (w + 1)) :
    (X + Y).toInt = X.toInt + Y.toInt := by
  have h2 := congrArg BitVec.toInt h
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)] at h2
  have := toInt_bounds X; have := toInt_bounds Y
  rw [bmod_succ (by omega) (by omega)] at h2; exact h2.symm

theorem sadd_ovf (X Y : BitVec w)
    (h : X.signExtend (w + 1) + Y.signExtend (w + 1) = (X + Y).signExtend (w + 1)) :
    X.saddOverflow Y = false := s_ovf_of_exact (X + Y) (sadd_exact X Y h)

theorem ssub_ovf (X Y : BitVec w)
    (h : X.signExtend (w + 1) - Y.signExtend (w + 1) = (X - Y).signExtend (w + 1)) :
    X.ssubOverflow Y = false := by
  have h2 := congrArg BitVec.toInt h
  rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)] at h2
  have := toInt_bounds X; have := toInt_bounds Y
  rw [bmod_succ (by omega) (by omega)] at h2
  exact s_ovf_of_exact (X - Y) h2.symm

theorem uadd_ovf (X Y : BitVec w)
    (h : X.setWidth (w + 1) + Y.setWidth (w + 1) = (X + Y).setWidth (w + 1)) :
    X.uaddOverflow Y = false := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth] at h2
  have hx := X.isLt; have hy := Y.isLt
  have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  have hm := Nat.mod_lt (X.toNat + Y.toNat) (Nat.two_pow_pos w)
  rw [Nat.mod_eq_of_lt (a := X.toNat) (by omega), Nat.mod_eq_of_lt (a := Y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := X.toNat + Y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := (X.toNat + Y.toNat) % 2 ^ w) (by omega)] at h2
  simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]; omega

theorem usub_ovf (X Y : BitVec w)
    (h : X.setWidth (w + 1) - Y.setWidth (w + 1) = (X - Y).setWidth (w + 1)) :
    X.usubOverflow Y = false := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth] at h2
  have hx := X.isLt; have hy := Y.isLt
  have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  have hm := Nat.mod_lt (2 ^ w - Y.toNat + X.toNat) (Nat.two_pow_pos w)
  rw [Nat.mod_eq_of_lt (a := X.toNat) (by omega), Nat.mod_eq_of_lt (a := Y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := (2 ^ w - Y.toNat + X.toNat) % 2 ^ w) (by omega)] at h2
  simp only [BitVec.usubOverflow, decide_eq_false_iff_not]
  intro hlt
  rw [Nat.mod_eq_of_lt (a := 2 ^ (w + 1) - Y.toNat + X.toNat) (by omega)] at h2; omega

end Ovf

/-! ## Integer operations & shared `WpG` arithmetic combinators -/

section IntOps
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Int.V (binSpec binS_eq)
open AIRLean.Sem.PoisonOr (value)
variable (e : SEnv)

theorem flags_nsw (fl : Flags) : (Concrete.intFlags fl).nsw = fl.contains "nsw" := by
  cases fl <;> rfl
theorem flags_nuw (fl : Flags) : (Concrete.intFlags fl).nuw = fl.contains "nuw" := by
  cases fl <;> rfl
theorem flags_exact (fl : Flags) : (Concrete.intFlags fl).exact = fl.contains "exact" := by
  cases fl <;> rfl

/-- `holds` of a 1-bit comparison node. -/
theorem holds_ofBool {c : Arg} {b : Bool} (h : c.val e.V 1 = (BitVec.ofBool b).setWidth 1) :
    holds e.V c ↔ b = true := by
  unfold holds; rw [h]; cases b <;> decide

theorem val1_of_holds {c : Arg} {b : Bool} (h : holds e.V c ↔ b = true) :
    c.val e.V 1 = BitVec.ofBool b := by
  unfold holds at h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst this
  rw [BitVec.getLsbD_ofBool]; simp only [decide_true, Bool.true_and]
  cases b <;> simp_all

theorem setWidth1 (b : Bool) : (BitVec.ofBool b).setWidth 1 = BitVec.ofBool b := by
  cases b <;> rfl

theorem wpg_noOvf {ext : Nat → Nat → Arg → SM Arg} {w v : Nat} {E : BitVec w → BitVec v}
    (hext : ∀ a, WpG e (ext w v a) fun r => r.val e.V v = E (a.val e.V w))
    {op : Symb.Op} (hn : op ≠ .var) {F : BitVec v → BitVec v → BitVec v}
    (hop : ∀ a b, ({ op, w := v, a, b } : Node).sem 0 (fun _ => 0) e.V = F (a.val e.V v) (b.val e.V v))
    (x y r : Arg) :
    WpG e (noOvf ext op w v x y r) fun c =>
      holds e.V c ↔ F (E (x.val e.V w)) (E (y.val e.V w)) = E (r.val e.V w) :=
  (hext x).seq fun _ => (hext y).seq fun _ => (hext r).seq fun _ =>
    (wpg_bin e hn).seq fun _ => (wpg_eqN e).mono fun _ h5 h4 h3 h2 h1 => by
      rw [h5, h4, hop, h1, h2, h3]

theorem binS_ok {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {op : BinOp} {f : IntSpec.IntFlags}
    {X Y Z : BitVec w} (h : binSpec op f (.value X) (.value Y) = .ok (.value Z)) :
    Int.V.binS op f w (u64 X) (u64 Y) = .ok (.int w (u64 Z)) := by
  rw [binS_eq h0 hw, h]; rfl

open AIRLean.Sem.IntSpec in
theorem add_spec {w : Nat} (f : IntSpec.IntFlags) (X Y : BitVec w)
    (hs : f.nsw = true → X.saddOverflow Y = false) (hu : f.nuw = true → X.uaddOverflow Y = false) :
    binSpec .add f (.value X) (.value Y) = .ok (.value (X + Y)) := by
  show Except.ok (IntSpec.add f X Y) = _
  unfold IntSpec.add; cases hn : f.nsw <;> cases hu' : f.nuw <;> simp_all

open AIRLean.Sem.IntSpec in
theorem sub_spec {w : Nat} (f : IntSpec.IntFlags) (X Y : BitVec w)
    (hs : f.nsw = true → X.ssubOverflow Y = false) (hu : f.nuw = true → X.usubOverflow Y = false) :
    binSpec .sub f (.value X) (.value Y) = .ok (.value (X - Y)) := by
  show Except.ok (IntSpec.sub f X Y) = _
  unfold IntSpec.sub; cases hn : f.nsw <;> cases hu' : f.nuw <;> simp_all

open AIRLean.Sem.IntSpec in
theorem mul_spec {w : Nat} (f : IntSpec.IntFlags) (X Y : BitVec w)
    (hs : f.nsw → X.signExtend (2 * w) * Y.signExtend (2 * w) = (X * Y).signExtend (2 * w))
    (hu : f.nuw → X.setWidth (2 * w) * Y.setWidth (2 * w) = (X * Y).setWidth (2 * w)) :
    binSpec .mul f (.value X) (.value Y) = .ok (.value (X * Y)) := by
  show Except.ok (IntSpec.mul f X Y) = _
  rw [IntObl.mul_value f X Y hs hu]

private theorem wpg_if_obl {α : Type} {b : Bool} {m : SM Arg} {why : String} {K : SM α}
    {P : Prop} {Q : α → Prop}
    (hm : WpG e m fun c => holds e.V c ↔ P)
    (hK : WpG e K fun a => (b = true → P) → Q a) :
    WpG e (if b = true then (m >>= fun c => oblige c why >>= fun _ => K) else K) Q := by
  split
  · exact hm.seq fun _ => (wpg_oblige e).seq fun _ => hK.mono fun _ hq ho hc => hq fun _ => hc.mp ho
  · exact hK.mono fun _ hq => hq fun hb => absurd hb ‹_›

private theorem wpg_binEqCheck {α : Type} {b : Bool} {op : Symb.Op} (hn : op ≠ .var)
    {w : Nat} {a1 a2 rhs : Arg} {why : String} {K : SM α} {Q : α → Prop}
    {F : BitVec w → BitVec w → BitVec w}
    (hop : ∀ u v, ({ op, w, a := u, b := v } : Node).sem 0 (fun _ => 0) e.V = F (u.val e.V w) (v.val e.V w))
    (hK : WpG e K fun a => (b = true → F (a1.val e.V w) (a2.val e.V w) = rhs.val e.V w) → Q a) :
    WpG e (if b = true then (bin op w a1 a2 >>= fun t => eqN w t rhs >>= fun c => oblige c why >>= fun _ => K)
      else K) Q := by
  split
  · exact (wpg_bin e hn).seq fun _ => (wpg_eqN e).seq fun _ => (wpg_oblige e).seq fun _ =>
      hK.mono fun _ hq ho heq ht => hq fun _ => by rw [← hop, ← ht]; exact heq.mp ho
  · exact hK.mono fun _ hq => hq fun hb => absurd hb ‹_›

private theorem wpg_shiftOk {w : Nat} {y : Arg} {why : String} :
    WpG e (cmp .ult w y (.imm w) >>= fun c => oblige c why) fun _ =>
      (y.val e.V w).ult (BitVec.ofNat w w) = true :=
  (wpg_cmp e (by decide)).seq fun _ => (wpg_oblige e).mono fun _ ho hc => (holds_ofBool e hc).mp ho

private theorem wpg_nonzero {w : Nat} {y : Arg} {why : String} :
    WpG e (eqN w y (.imm 0) >>= fun a => not1 a >>= fun c => oblige c why) fun _ =>
      y.val e.V w ≠ 0#w :=
  (wpg_eqN e).seq fun _ => (wpg_not1 e).seq fun _ => (wpg_oblige e).mono fun _ ho hn heq =>
    (not_congr heq).mp (hn.mp ho)

private theorem wpg_noSOvf {w : Nat} {x y : Arg} {why : String} :
    WpG e (eqN w x (.imm (2 ^ (w - 1))) >>= fun a => eqN w y (.imm (2 ^ w - 1)) >>= fun b =>
      and1 a b >>= fun c1 => not1 c1 >>= fun c => oblige c why) fun _ =>
      ¬ (x.val e.V w = BitVec.ofNat w (2 ^ (w - 1)) ∧ y.val e.V w = BitVec.ofNat w (2 ^ w - 1)) :=
  (wpg_eqN e).seq fun _ => (wpg_eqN e).seq fun _ => (wpg_and1 e).seq fun _ =>
    (wpg_not1 e).seq fun _ => (wpg_oblige e).mono fun _ ho hn hand hb ha => by
      have := hn.mp ho; rw [hand, ha, hb] at this; exact this

private theorem wpg_intBin_ovf {op : BinOp} {sop : Symb.Op} (hn : sop ≠ .var) {fl : Flags}
    {w v : Nat} {x y : Arg} {whyS whyU : String} (h0 : 0 < w) (hw : w ≤ 64)
    {F : BitVec w → BitVec w → BitVec w} {Fv : BitVec v → BitVec v → BitVec v}
    (hopW : ∀ a b, ({ op := sop, w, a, b } : Node).sem 0 (fun _ => 0) e.V = F (a.val e.V w) (b.val e.V w))
    (hopV : ∀ a b, ({ op := sop, w := v, a, b } : Node).sem 0 (fun _ => 0) e.V = Fv (a.val e.V v) (b.val e.V v))
    (hspec : ∀ X Y : BitVec w,
      ((Concrete.intFlags fl).nsw = true → Fv (X.signExtend v) (Y.signExtend v) = (F X Y).signExtend v) →
      ((Concrete.intFlags fl).nuw = true → Fv (X.setWidth v) (Y.setWidth v) = (F X Y).setWidth v) →
      binSpec op (Concrete.intFlags fl) (.value X) (.value Y) = .ok (.value (F X Y))) :
    WpG e (do
      let r ← bin sop w x y
      if fl.contains "nsw" = true then do let c ← noOvf sext sop w v x y r; oblige c whyS
      if fl.contains "nuw" = true then do let c ← noOvf zext sop w v x y r; oblige c whyU
      pure r) fun r =>
      Int.V.binS op (Concrete.intFlags fl) w (u64 (x.val e.V w)) (u64 (y.val e.V w)) =
        .ok (.int w (u64 (r.val e.V w))) :=
  (wpg_bin e hn).seq fun r =>
    wpg_if_obl e (wpg_noOvf e (fun a => wpg_sext e (a := a)) hn hopV x y r) <|
    wpg_if_obl e (wpg_noOvf e (fun a => wpg_zext e (a := a)) hn hopV x y r) <|
    WpG.pure fun hu hs hr => by
      have e1 := hr.trans (hopW _ _); rw [e1] at hs hu ⊢
      exact binS_ok h0 hw (hspec _ _ (fun h => hs (flags_nsw fl ▸ h)) (fun h => hu (flags_nuw fl ▸ h)))

private theorem wpg_intShift_exact {op : BinOp} {sop : Symb.Op} (hn : sop ≠ .var) {fl : Flags}
    {w : Nat} {x y : Arg} {whyS whyE : String} (h0 : 0 < w) (hw : w ≤ 64)
    {F : BitVec w → BitVec w → BitVec w}
    (hop : ∀ a b, ({ op := sop, w, a, b } : Node).sem 0 (fun _ => 0) e.V = F (a.val e.V w) (b.val e.V w))
    (hspec : ∀ X Y : BitVec w, Y.ult (BitVec.ofNat w w) = true →
      ((Concrete.intFlags fl).exact = true → F X Y <<< Y = X) →
      binSpec op (Concrete.intFlags fl) (.value X) (.value Y) = .ok (.value (F X Y))) :
    WpG e (do
      let c ← cmp .ult w y (.imm w); oblige c whyS
      let r ← bin sop w x y
      if fl.contains "exact" = true then do let t ← bin .shl w r y; let c ← eqN w t x; oblige c whyE
      pure r) fun r =>
      Int.V.binS op (Concrete.intFlags fl) w (u64 (x.val e.V w)) (u64 (y.val e.V w)) =
        .ok (.int w (u64 (r.val e.V w))) :=
  (wpg_cmp e (by decide)).seq fun _ => (wpg_oblige e).seq fun _ => (wpg_bin e hn).seq fun _ =>
    wpg_binEqCheck e (by decide) (F := (· <<< ·)) (fun _ _ => rfl) <|
    WpG.pure fun hex hr ho hc => by
      have e2 := hr.trans (hop _ _); rw [e2] at hex ⊢
      exact binS_ok h0 hw (hspec _ _ ((holds_ofBool e hc).mp ho) (fun h => hex (flags_exact fl ▸ h)))

theorem wpg_intBin {op : BinOp} {fl : Flags} {w : Nat} {x y : Arg} (h0 : 0 < w) (hw : w ≤ 64) :
    WpG e (intBin op fl w x y) fun r =>
      Int.V.binS op (Concrete.intFlags fl) w (u64 (x.val e.V w)) (u64 (y.val e.V w)) =
        .ok (.int w (u64 (r.val e.V w))) := by
  cases op
  case add =>
    simp only [intBin, show (BinOp.add == BinOp.mul) = false from rfl, Bool.false_eq_true, ite_false]
    exact wpg_intBin_ovf e (by decide) h0 hw (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ hs hu => add_spec _ _ _ (fun h => sadd_ovf _ _ (hs h)) (fun h => uadd_ovf _ _ (hu h))
  case sub =>
    simp only [intBin, show (BinOp.sub == BinOp.mul) = false from rfl, Bool.false_eq_true, ite_false]
    exact wpg_intBin_ovf e (by decide) h0 hw (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ hs hu => sub_spec _ _ _ (fun h => ssub_ovf _ _ (hs h)) (fun h => usub_ovf _ _ (hu h))
  case mul =>
    simp only [intBin, show (BinOp.mul == BinOp.mul) = true from rfl, ite_true]
    exact wpg_intBin_ovf e (by decide) h0 hw (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => mul_spec _ _ _
  case and | or | xor =>
    simp only [intBin]
    exact (wpg_bin e (by decide)).mono fun _ hr => by rw [hr]; exact binS_ok h0 hw rfl
  case shl =>
    simp only [intBin]
    exact (wpg_shiftOk e).seq fun _ => (wpg_bin e (by decide)).seq fun _ =>
      wpg_binEqCheck e (by decide) (F := BitVec.sshiftRight') (fun _ _ => rfl) <|
      wpg_binEqCheck e (by decide) (F := (· >>> ·)) (fun _ _ => rfl) <|
      WpG.pure fun hnu hns hr hlt => by
        have e2 : _ = x.val e.V w <<< y.val e.V w := hr; rw [e2] at hns hnu ⊢
        exact binS_ok h0 hw (by show Except.ok (IntSpec.shl _ _ _) = _
                                rw [IntObl.shl_value _ _ _ hlt (fun h => hns (flags_nsw fl ▸ h))
                                  (fun h => hnu (flags_nuw fl ▸ h))])
  case lshr =>
    simp only [intBin, show (BinOp.lshr == BinOp.lshr) = true from rfl, ite_true]
    exact wpg_intShift_exact e (by decide) h0 hw (F := (· >>> ·)) (fun _ _ => rfl)
      fun _ _ ho hex => by show Except.ok (IntSpec.lshr _ _ _) = _; rw [IntObl.lshr_value _ _ _ ho hex]
  case ashr =>
    simp only [intBin, show (BinOp.ashr == BinOp.lshr) = false from rfl, Bool.false_eq_true, ite_false]
    exact wpg_intShift_exact e (by decide) h0 hw (F := BitVec.sshiftRight') (fun _ _ => rfl)
      fun _ _ ho hex => by show Except.ok (IntSpec.ashr _ _ _) = _; rw [IntObl.ashr_value _ _ _ ho hex]
  case udiv =>
    simp only [intBin, show (BinOp.udiv == BinOp.udiv) = true from rfl, ite_true]
    exact (wpg_nonzero e).seq fun _ => wpg_binEqCheck e (by decide) (F := BitVec.umod) (fun _ _ => rfl) <|
      (wpg_bin e (by decide)).mono fun _ hr hex hnz => by
        rw [hr]; exact binS_ok h0 hw (by simp only [binSpec]; rw [Int.V.liftDiv_val (fun _ => by simp [IntSpec.udiv])]
                                         exact IntObl.udiv_value _ _ _ hnz (fun h => hex (flags_exact fl ▸ h)))
  case urem =>
    simp only [intBin, show (BinOp.urem == BinOp.udiv) = false from rfl, Bool.false_eq_true, ite_false]
    exact (wpg_nonzero e).seq fun _ => (wpg_bin e (by decide)).mono fun _ hr hnz => by
      rw [hr]; exact binS_ok h0 hw (by simp only [binSpec]; rw [Int.V.liftDiv_val (fun _ => by simp [IntSpec.urem])]
                                       exact IntObl.urem_value _ _ hnz)
  case sdiv =>
    simp only [intBin, show (BinOp.sdiv == BinOp.sdiv) = true from rfl, ite_true]
    exact (wpg_nonzero e).seq fun _ => (wpg_noSOvf e).seq fun _ =>
      wpg_binEqCheck e (by decide) (F := BitVec.srem) (fun _ _ => rfl) <|
      (wpg_bin e (by decide)).mono fun _ hr hex hov hnz => by
        rw [hr]; exact binS_ok h0 hw (by simp only [binSpec]; rw [Int.V.liftDiv_val (fun _ => by simp [IntSpec.sdiv])]
                                         exact IntObl.sdiv_value _ _ _ hnz hov (fun h => hex (flags_exact fl ▸ h)))
  case srem =>
    simp only [intBin, show (BinOp.srem == BinOp.sdiv) = false from rfl, Bool.false_eq_true, ite_false]
    exact (wpg_nonzero e).seq fun _ => (wpg_noSOvf e).seq fun _ =>
      (wpg_bin e (by decide)).mono fun _ hr hov hnz => by
        rw [hr]; exact binS_ok h0 hw (by simp only [binSpec]; rw [Int.V.liftDiv_val (fun _ => by simp [IntSpec.srem])]
                                         exact IntObl.srem_value _ _ hnz hov)
  all_goals exact WpG.unsup

theorem wpg_icmpN {p : ICmp} {w : Nat} {x y : Arg} :
    WpG e (icmpN p w x y) fun r =>
      r.val e.V 1 = BitVec.ofBool (IntSpec.icmp p (x.val e.V w) (y.val e.V w)) := by
  cases p <;> simp only [icmpN]
  case eq => exact (wpg_eqN e).mono fun _ h => val1_of_holds e (by rw [h]; simp [IntSpec.icmp])
  case ne =>
    exact (wpg_eqN e).seq fun _ => (wpg_not1 e).mono fun _ h2 h1 =>
      val1_of_holds e (by rw [h2, h1]; simp [IntSpec.icmp])
  all_goals exact (wpg_cmp e (by decide)).mono fun _ h => h.trans (setWidth1 _)

end IntOps

end AIRLean.Prove
