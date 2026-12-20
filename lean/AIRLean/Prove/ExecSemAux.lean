import AIRLean.Prove.FloatBVSem
import AIRLean.Prove.Exec
import AIRLean.Prove.IntObl

/-!
# Reasoning about prove mode's step monad

`Wp V m0 mf m s Q`: every successful run of `m : SM α` from `s` extends the state (`SLe`), and,
when the state after it is good under `V` (`Good`: its DAG's values are `V`, its obligations
hold), the result satisfies `Q`. Weakest-precondition rules for `bind`, `pure`, the DAG
constructors (from `DagSem`'s value lemmas) and `oblige`, and for `intBin`, `icmpN` and
`noOvf` against `IntSpec`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem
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
    (h : Wp x s fun a s1 => Wp (f a) s1 Q) : Wp (x >>= f) s Q := by
  intro b s'' hr
  simp only [StateT.run, bind, StateT.bind, Except.bind] at hr
  split at hr
  · cases hr
  · rename_i r hx
    obtain ⟨a, s1⟩ := r
    obtain ⟨h1, h2⟩ := h a s1 hx
    obtain ⟨h3, h4⟩ := h2 b s'' hr
    exact ⟨h1.trans h3, h4⟩

theorem wp_pure {α : Type} {a : α} {s : SS} {Q : α → SS → Prop} (h : Q a s) :
    Wp (pure a : SM α) s Q := by
  intro b s' hr
  simp only [StateT.run, pure, StateT.pure, Except.pure] at hr
  cases hr; exact ⟨SLe.refl _, h⟩

theorem wp_throw {α : Type} {e : String} {s : SS} {Q : α → SS → Prop} :
    Wp (throw e : SM α) s Q := by
  intro b s' hr
  simp only [StateT.run, throw, throwThe, MonadExceptOf.throw] at hr
  cases hr

theorem wp_unsup {α : Type} {e : String} {s : SS} {Q : α → SS → Prop} :
    Wp (unsup e : SM α) s Q := wp_throw

theorem wp_unless {α : Type} {b : Bool} {m : String} {f : Unit → SM α} {s : SS}
    {Q : α → SS → Prop} (h : b = true → Wp (f ()) s Q) :
    Wp ((if b = true then pure () else unsup m) >>= f) s Q := by
  refine wp_bind ?_
  split
  · exact wp_pure (h ‹_›)
  · exact wp_unsup

theorem wp_unlessP {α : Type} {c : Prop} [Decidable c] {m : String} {f : Unit → SM α} {s : SS}
    {Q : α → SS → Prop} (h : c → Wp (f ()) s Q) :
    Wp ((if c then pure () else unsup m) >>= f) s Q := by
  refine wp_bind ?_
  split
  · exact wp_pure (h ‹_›)
  · exact wp_unsup

theorem wp_if_unsup {α β : Type} {b : Bool} {m : String} {A : SM α} {f : β → SM α} {s : SS}
    {Q : α → SS → Prop} (h : b = true → Wp A s Q) :
    Wp (if b = true then A else (unsup m >>= f)) s Q := by
  split
  · exact h ‹_›
  · exact wp_bind wp_unsup

theorem wp_if_unsupP {α β : Type} {c : Prop} [Decidable c] {m : String} {A : SM α}
    {f : β → SM α} {s : SS} {Q : α → SS → Prop} (h : c → Wp A s Q) :
    Wp (if c then A else (unsup m >>= f)) s Q := by
  split
  · exact h ‹_›
  · exact wp_bind wp_unsup

theorem wp_mono {α : Type} {m : SM α} {s : SS} {Q Q' : α → SS → Prop} (h : Wp m s Q)
    (hq : ∀ a s', SLe s s' → Q a s' → Q' a s') : Wp m s Q' := by
  intro a s' hr
  obtain ⟨h1, h2⟩ := h a s' hr
  exact ⟨h1, hq a s' h1 h2⟩

theorem wp_discard {α : Type} {x : SM α} {s : SS} {Q : Unit → SS → Prop}
    (h : Wp x s fun _ s' => Q () s') : Wp (discard x) s Q := by
  intro u s' hr
  simp only [discard, Functor.mapConst, Function.comp, Function.const, StateT.run, StateT.map,
    bind, Except.bind, pure, Except.pure] at hr
  split at hr
  · cases hr
  · rename_i r hx
    cases hr
    exact h r.1 r.2 hx

theorem liftD_run (f : Dag → Dag × Arg) (s : SS) :
    (liftD f).run s = .ok ((f s.dag).2, { s with dag := (f s.dag).1 }) := rfl

section
variable (e : SEnv)

/-- A DAG constructor with a value lemma. -/
theorem wp_dag {f : Dag → Dag × Arg} {P : Arg → Prop} {s : SS} {Q : Arg → SS → Prop}
    (hf : ∀ d' r, f s.dag = (d', r) → s.dag.Sub d' ∧ (d'.Cons e.V e.m0 e.mf → P r))
    (k : ∀ r s', SLe s s' → (Good e s' → P r) → Q r s') : Wp (liftD f) s Q := by
  intro a s' hr
  rw [liftD_run] at hr
  cases hr
  obtain ⟨h1, h2⟩ := hf _ _ rfl
  have hle : SLe s { s with dag := (f s.dag).1 } := ⟨h1, fun _ h => h⟩
  exact ⟨hle, k _ _ hle fun g => h2 g.1⟩

variable {s : SS} {Q : Arg → SS → Prop}

theorem wp_bin {op : Symb.Op} {w : Nat} {a b : Arg} (hn : op ≠ .var)
    (k : ∀ r s', SLe s s' →
      (Good e s' → r.val e.V w = ({ op, w, a, b } : Node).sem 0 (fun _ => 0) e.V) → Q r s') :
    Wp (bin op w a b) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := bin_val hn h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_cmp {op : Symb.Op} {aw : Nat} {a b : Arg} (hn : op ≠ .var)
    (k : ∀ r s', SLe s s' →
      (Good e s' → r.val e.V 1 = ({ op, w := 1, aw, a, b } : Node).sem 0 (fun _ => 0) e.V) →
      Q r s') :
    Wp (cmp op aw a b) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := cmp_val hn h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_zext {aw w : Nat} {a : Arg}
    (k : ∀ r s', SLe s s' → (Good e s' → r.val e.V w = (a.val e.V aw).setWidth w) → Q r s') :
    Wp (zext aw w a) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := zext_val h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_sext {aw w : Nat} {a : Arg}
    (k : ∀ r s', SLe s s' → (Good e s' → r.val e.V w = (a.val e.V aw).signExtend w) → Q r s') :
    Wp (sext aw w a) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := sext_val h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_extract {aw lo w : Nat} {a : Arg}
    (k : ∀ r s', SLe s s' → (Good e s' → r.val e.V w = (a.val e.V aw).extractLsb' lo w) →
      Q r s') :
    Wp (extract aw lo w a) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := extract_val h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_ite {w : Nat} {c a b : Arg}
    (k : ∀ r s', SLe s s' →
      (Good e s' → r.val e.V w = bif (c.val e.V 1).getLsbD 0 then a.val e.V w else b.val e.V w) →
      Q r s') :
    Wp (ite w c a b) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := ite_val h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_not1 {a : Arg}
    (k : ∀ r s', SLe s s' → (Good e s' → (holds e.V r ↔ ¬ holds e.V a)) → Q r s') :
    Wp (not1 a) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := not1_val h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_and1 {a b : Arg}
    (k : ∀ r s', SLe s s' → (Good e s' → (holds e.V r ↔ holds e.V a ∧ holds e.V b)) → Q r s') :
    Wp (and1 a b) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := and1_val h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_eqN {w : Nat} {a b : Arg}
    (k : ∀ r s', SLe s s' → (Good e s' → (holds e.V r ↔ a.val e.V w = b.val e.V w)) → Q r s') :
    Wp (eqN w a b) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := eq_val h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem wp_opq {o : Opq} {a b c : Arg}
    (k : ∀ r s', SLe s s' →
      (Good e s' → (r.val e.V o.width).toNat = (o.evalA e.V a b c).toNat % 2 ^ o.width) →
      Q r s') :
    Wp (opq o a b c) s Q :=
  wp_dag e (fun _ _ h => let ⟨h1, h2⟩ := FloatBV.opq_val h; ⟨h1, h2 e.V e.m0 e.mf⟩) k

theorem holds_imm1 : holds e.V (.imm 1) := by simp [holds, Arg.val]

theorem wp_oblige {a : Arg} {why : String} {Q : Unit → SS → Prop}
    (k : ∀ s', SLe s s' → (Good e s' → holds e.V a) → Q () s') : Wp (oblige a why) s Q := by
  unfold oblige
  split
  · exact wp_pure (k s (SLe.refl s) fun _ => holds_imm1 e)
  · intro u s' hr
    simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      pure, Except.pure] at hr
    cases hr
    have hle : SLe s { s with obls := s.obls.push (a, why) } :=
      ⟨Dag.Sub.refl _, fun x hx => Array.mem_push_of_mem _ hx⟩
    exact ⟨hle, k _ hle fun g => g.2 (a, why) (Array.mem_push_self ..)⟩

end

/-! ## Overflow obligations -/

section Ovf
variable {w : Nat}

theorem toInt_bounds (X : BitVec w) : -2 ^ w ≤ 2 * X.toInt ∧ 2 * X.toInt < 2 ^ w :=
  ⟨BitVec.le_two_mul_toInt, BitVec.two_mul_toInt_lt⟩

theorem bmod_succ {z : Int} (h1 : -2 ^ w ≤ z) (h2 : z < 2 ^ w) : z.bmod (2 ^ (w + 1)) = z := by
  have e1 : ((2 ^ (w + 1) : Nat) : Int) / 2 = 2 ^ w := by
    rw [Nat.pow_succ]; push_cast; omega
  have e2 : (((2 ^ (w + 1) : Nat) : Int) + 1) / 2 = 2 ^ w := by
    rw [Nat.pow_succ]; push_cast; omega
  exact Int.bmod_eq_of_le (by rw [e1]; omega) (by rw [e2]; omega)

/-- The `nsw` obligation of `add`: no signed overflow, the sum is exact. -/
theorem sadd_exact (X Y : BitVec w)
    (h : X.signExtend (w + 1) + Y.signExtend (w + 1) = (X + Y).signExtend (w + 1)) :
    (X + Y).toInt = X.toInt + Y.toInt := by
  have h2 := congrArg BitVec.toInt h
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)] at h2
  have := toInt_bounds X; have := toInt_bounds Y
  rw [bmod_succ (by omega) (by omega)] at h2
  exact h2.symm

theorem sadd_ovf (X Y : BitVec w)
    (h : X.signExtend (w + 1) + Y.signExtend (w + 1) = (X + Y).signExtend (w + 1)) :
    X.saddOverflow Y = false := by
  have e := sadd_exact X Y h
  have b := toInt_bounds (X + Y)
  cases w with
  | zero => simp [BitVec.saddOverflow, BitVec.toInt_zero_length]
  | succ v =>
    have eK : (2 : Int) ^ (v + 1) = 2 * 2 ^ v := by rw [Int.pow_succ]; omega
    rw [eK] at b
    simp only [BitVec.saddOverflow, Nat.add_sub_cancel, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    omega

theorem ssub_ovf (X Y : BitVec w)
    (h : X.signExtend (w + 1) - Y.signExtend (w + 1) = (X - Y).signExtend (w + 1)) :
    X.ssubOverflow Y = false := by
  have h2 := congrArg BitVec.toInt h
  rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)] at h2
  have := toInt_bounds X; have := toInt_bounds Y
  rw [bmod_succ (by omega) (by omega)] at h2
  have b := toInt_bounds (X - Y)
  cases w with
  | zero => simp [BitVec.ssubOverflow, BitVec.toInt_zero_length]
  | succ v =>
    have eK : (2 : Int) ^ (v + 1) = 2 * 2 ^ v := by rw [Int.pow_succ]; omega
    rw [eK] at b
    simp only [BitVec.ssubOverflow, Nat.add_sub_cancel, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    omega

theorem uadd_ovf (X Y : BitVec w)
    (h : X.setWidth (w + 1) + Y.setWidth (w + 1) = (X + Y).setWidth (w + 1)) :
    X.uaddOverflow Y = false := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth] at h2
  have hx := X.isLt; have hy := Y.isLt
  have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  rw [Nat.mod_eq_of_lt (a := X.toNat) (by omega), Nat.mod_eq_of_lt (a := Y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := X.toNat + Y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := (X.toNat + Y.toNat) % 2 ^ w) (by have := Nat.mod_lt (X.toNat + Y.toNat) (Nat.two_pow_pos w); omega)] at h2
  simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]
  have := Nat.mod_lt (X.toNat + Y.toNat) (Nat.two_pow_pos w)
  omega

theorem usub_ovf (X Y : BitVec w)
    (h : X.setWidth (w + 1) - Y.setWidth (w + 1) = (X - Y).setWidth (w + 1)) :
    X.usubOverflow Y = false := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth] at h2
  have hx := X.isLt; have hy := Y.isLt
  have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  rw [Nat.mod_eq_of_lt (a := X.toNat) (by omega), Nat.mod_eq_of_lt (a := Y.toNat) (by omega)] at h2
  have hm := Nat.mod_lt (2 ^ w - Y.toNat + X.toNat) (Nat.two_pow_pos w)
  rw [Nat.mod_eq_of_lt (a := (2 ^ w - Y.toNat + X.toNat) % 2 ^ w) (by omega)] at h2
  simp only [BitVec.usubOverflow, decide_eq_false_iff_not]
  intro hlt
  have : (2 ^ (w + 1) - Y.toNat + X.toNat) % 2 ^ (w + 1) = 2 ^ (w + 1) - Y.toNat + X.toNat :=
    Nat.mod_eq_of_lt (by omega)
  omega

end Ovf

/-! ## Integer operations -/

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

theorem wp_noOvf {ext : Nat → Nat → Arg → SM Arg} {w v : Nat} {E : BitVec w → BitVec v}
    (hext : ∀ (a : Arg) (s : SS) (Q : Arg → SS → Prop),
      (∀ r s', SLe s s' → (Good e s' → r.val e.V v = E (a.val e.V w)) → Q r s') →
      Wp (ext w v a) s Q)
    {op : Symb.Op} (hn : op ≠ .var) {F : BitVec v → BitVec v → BitVec v}
    (hop : ∀ a b, ({ op, w := v, a, b } : Node).sem 0 (fun _ => 0) e.V = F (a.val e.V v) (b.val e.V v))
    {x y r : Arg} {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ c s', SLe s s' →
      (Good e s' → (holds e.V c ↔ F (E (x.val e.V w)) (E (y.val e.V w)) = E (r.val e.V w))) →
      Q c s') :
    Wp (noOvf ext op w v x y r) s Q := by
  unfold noOvf
  refine wp_bind (hext _ _ _ fun xe s1 h1 v1 => ?_)
  refine wp_bind (hext _ _ _ fun ye s2 h2 v2 => ?_)
  refine wp_bind (hext _ _ _ fun re s3 h3 v3 => ?_)
  refine wp_bind (wp_bin e hn fun we s4 h4 v4 => ?_)
  refine wp_eqN e fun c s5 h5 v5 => k c s5 (h1.trans (h2.trans (h3.trans (h4.trans h5)))) ?_
  intro g
  have g4 := g.mono h5; have g3 := g4.mono h4; have g2 := g3.mono h3; have g1 := g2.mono h2
  rw [v5 g, v4 g4, hop, v1 g1, v2 g2, v3 g3]

theorem wp_sextE {w v : Nat} (a : Arg) (s : SS) (Q : Arg → SS → Prop)
    (k : ∀ r s', SLe s s' → (Good e s' → r.val e.V v = (a.val e.V w).signExtend v) → Q r s') :
    Wp (sext w v a) s Q := wp_sext e k
theorem wp_zextE {w v : Nat} (a : Arg) (s : SS) (Q : Arg → SS → Prop)
    (k : ∀ r s', SLe s s' → (Good e s' → r.val e.V v = (a.val e.V w).setWidth v) → Q r s') :
    Wp (zext w v a) s Q := wp_zext e k

theorem binS_ok {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {op : BinOp} {f : IntSpec.IntFlags}
    {X Y Z : BitVec w} (h : binSpec op f (.value X) (.value Y) = .ok (.value Z)) :
    Int.V.binS op f w (u64 X) (u64 Y) = .ok (.int w (u64 Z)) := by
  rw [binS_eq h0 hw, h]; rfl

theorem wp_if_obl {α : Type} {b : Bool} {m : SM Arg} {why : String} {K : SM α} {P : Prop}
    {s : SS} {Q : α → SS → Prop}
    (hm : ∀ s (Q : Arg → SS → Prop),
      (∀ c s', SLe s s' → (Good e s' → (holds e.V c ↔ P)) → Q c s') → Wp m s Q)
    (hK : ∀ s', SLe s s' → (Good e s' → b = true → P) → Wp K s' Q) :
    Wp (if b = true then (m >>= fun c => oblige c why >>= fun _ => K) else K) s Q := by
  split
  · refine wp_bind (hm _ _ fun c s1 h1 v1 => wp_bind (wp_oblige e fun s2 h2 o2 =>
      hK s2 (h1.trans h2) fun g _ => (v1 (g.mono h2)).mp (o2 g)))
  · exact hK s (SLe.refl s) fun _ hb => absurd hb ‹_›

open AIRLean.Sem.IntSpec in
theorem add_spec {w : Nat} (f : IntSpec.IntFlags) (X Y : BitVec w)
    (hs : f.nsw = true → X.saddOverflow Y = false) (hu : f.nuw = true → X.uaddOverflow Y = false) :
    binSpec .add f (.value X) (.value Y) = .ok (.value (X + Y)) := by
  show Except.ok (IntSpec.add f X Y) = _
  unfold IntSpec.add
  cases hn : f.nsw <;> cases hu' : f.nuw <;> simp_all

open AIRLean.Sem.IntSpec in
theorem sub_spec {w : Nat} (f : IntSpec.IntFlags) (X Y : BitVec w)
    (hs : f.nsw = true → X.ssubOverflow Y = false) (hu : f.nuw = true → X.usubOverflow Y = false) :
    binSpec .sub f (.value X) (.value Y) = .ok (.value (X - Y)) := by
  show Except.ok (IntSpec.sub f X Y) = _
  unfold IntSpec.sub
  cases hn : f.nsw <;> cases hu' : f.nuw <;> simp_all

theorem wp_if_obl2 {α : Type} {b : Bool} {m1 : SM Arg} {m2 : Arg → SM Arg} {why : String}
    {K : SM α} {P : Prop} {s : SS} {Q : α → SS → Prop}
    (hm : ∀ s (Q : Arg → SS → Prop),
      (∀ c s', SLe s s' → (Good e s' → (holds e.V c ↔ P)) → Q c s') →
        Wp m1 s fun t s1 => Wp (m2 t) s1 Q)
    (hK : ∀ s', SLe s s' → (Good e s' → b = true → P) → Wp K s' Q) :
    Wp (if b = true then (m1 >>= fun t => m2 t >>= fun c => oblige c why >>= fun _ => K)
      else K) s Q := by
  split
  · refine wp_bind (wp_mono (hm _ _ fun c s1 h1 v1 => wp_bind (wp_oblige e fun s2 h2 o2 =>
      hK s2 (h1.trans h2) fun g _ => (v1 (g.mono h2)).mp (o2 g))) fun t s1 _ h => wp_bind h)
  · exact hK s (SLe.refl s) fun _ hb => absurd hb ‹_›

theorem wp_shiftOk {w : Nat} {y : Arg} {why : String} {s : SS} {Q : Unit → SS → Prop}
    (k : ∀ s', SLe s s' → (Good e s' → (y.val e.V w).ult (BitVec.ofNat w w) = true) → Q () s') :
    Wp (cmp .ult w y (.imm w) >>= fun c => oblige c why) s Q :=
  wp_bind (wp_cmp e (by decide) fun c s1 h1 v1 => wp_oblige e fun s2 h2 o2 =>
    k s2 (h1.trans h2) fun g => (holds_ofBool e (v1 (g.mono h2))).mp (o2 g))

theorem wp_nonzero {w : Nat} {y : Arg} {why : String} {s : SS} {Q : Unit → SS → Prop}
    (k : ∀ s', SLe s s' → (Good e s' → y.val e.V w ≠ 0#w) → Q () s') :
    Wp (eqN w y (.imm 0) >>= fun a => not1 a >>= fun c => oblige c why) s Q :=
  wp_bind (wp_eqN e fun _a _s1 h1 v1 => wp_bind (wp_not1 e fun _c _s2 h2 v2 =>
    wp_oblige e fun s3 h3 o3 => k s3 (h1.trans (h2.trans h3)) fun g =>
      (not_congr (v1 ((g.mono h3).mono h2))).mp ((v2 (g.mono h3)).mp (o3 g))))

theorem wp_noSOvf {w : Nat} {x y : Arg} {why : String} {s : SS} {Q : Unit → SS → Prop}
    (k : ∀ s', SLe s s' → (Good e s' → ¬ (x.val e.V w = BitVec.ofNat w (2 ^ (w - 1)) ∧
      y.val e.V w = BitVec.ofNat w (2 ^ w - 1))) → Q () s') :
    Wp (eqN w x (.imm (2 ^ (w - 1))) >>= fun a => eqN w y (.imm (2 ^ w - 1)) >>= fun b =>
      and1 a b >>= fun c1 => not1 c1 >>= fun c => oblige c why) s Q :=
  wp_bind (wp_eqN e fun a s1 h1 v1 => wp_bind (wp_eqN e fun b s2 h2 v2 =>
    wp_bind (wp_and1 e fun c1 s3 h3 v3 => wp_bind (wp_not1 e fun c s4 h4 v4 =>
      wp_oblige e fun s5 h5 o5 => k s5 (h1.trans (h2.trans (h3.trans (h4.trans h5)))) fun g => by
        have g4 := g.mono h5; have g3 := g4.mono h4; have g2 := g3.mono h3; have g1 := g2.mono h2
        have := (v4 g4).mp (o5 g)
        rw [v3 g3, v1 g1, v2 g2] at this
        exact this))))

open AIRLean.Sem.IntSpec in
theorem mul_spec {w : Nat} (f : IntSpec.IntFlags) (X Y : BitVec w)
    (hs : f.nsw → X.signExtend (2 * w) * Y.signExtend (2 * w) = (X * Y).signExtend (2 * w))
    (hu : f.nuw → X.setWidth (2 * w) * Y.setWidth (2 * w) = (X * Y).setWidth (2 * w)) :
    binSpec .mul f (.value X) (.value Y) = .ok (.value (X * Y)) := by
  show Except.ok (IntSpec.mul f X Y) = _
  rw [IntObl.mul_value f X Y hs hu]

theorem wp_intBin {op : BinOp} {fl : Flags} {w : Nat} {x y : Arg} (h0 : 0 < w) (hw : w ≤ 64)
    {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → Int.V.binS op (Concrete.intFlags fl) w
      (u64 (x.val e.V w)) (u64 (y.val e.V w)) = .ok (.int w (u64 (r.val e.V w)))) → Q r s') :
    Wp (intBin op fl w x y) s Q := by
  have nsw : ∀ {P : Prop}, ((Concrete.intFlags fl).nsw → P) ↔ (fl.contains "nsw" = true → P) := by
    intro P; rw [flags_nsw]
  have nuw : ∀ {P : Prop}, ((Concrete.intFlags fl).nuw → P) ↔ (fl.contains "nuw" = true → P) := by
    intro P; rw [flags_nuw]
  have exact : ∀ {P : Prop}, ((Concrete.intFlags fl).exact → P) ↔
      (fl.contains "exact" = true → P) := by
    intro P; rw [flags_exact]
  cases op
  case add =>
    simp only [intBin, show (BinOp.add == BinOp.mul) = false from rfl, Bool.false_eq_true,
      ite_false]
    refine wp_bind (wp_bin e (by decide) fun r s1 h1 v1 => ?_)
    refine wp_if_obl e (fun s Q k => wp_noOvf e (wp_sextE e) (by decide) (F := (· + ·))
      (fun _ _ => rfl) k) fun s2 h2 p2 => ?_
    refine wp_if_obl e (fun s Q k => wp_noOvf e (wp_zextE e) (by decide) (F := (· + ·))
      (fun _ _ => rfl) k) fun s3 h3 p3 => ?_
    refine wp_pure (k r s3 (h1.trans (h2.trans h3)) fun g => ?_)
    have g2 := g.mono h3; have g1 := g2.mono h2
    have q2 := p2 g2; have q3 := p3 g; have e1 := v1 g1
    rw [e1] at q2 q3 ⊢
    exact binS_ok h0 hw (add_spec _ _ _
      (fun h => sadd_ovf _ _ (q2 (by rw [← flags_nsw]; exact h)))
      (fun h => uadd_ovf _ _ (q3 (by rw [← flags_nuw]; exact h))))
  case sub =>
    simp only [intBin, show (BinOp.sub == BinOp.mul) = false from rfl, Bool.false_eq_true,
      ite_false]
    refine wp_bind (wp_bin e (by decide) fun r s1 h1 v1 => ?_)
    refine wp_if_obl e (fun s Q k => wp_noOvf e (wp_sextE e) (by decide) (F := (· - ·))
      (fun _ _ => rfl) k) fun s2 h2 p2 => ?_
    refine wp_if_obl e (fun s Q k => wp_noOvf e (wp_zextE e) (by decide) (F := (· - ·))
      (fun _ _ => rfl) k) fun s3 h3 p3 => ?_
    refine wp_pure (k r s3 (h1.trans (h2.trans h3)) fun g => ?_)
    have g2 := g.mono h3; have g1 := g2.mono h2
    have q2 := p2 g2; have q3 := p3 g; have e1 := v1 g1
    rw [e1] at q2 q3 ⊢
    exact binS_ok h0 hw (sub_spec _ _ _
      (fun h => ssub_ovf _ _ (q2 (by rw [← flags_nsw]; exact h)))
      (fun h => usub_ovf _ _ (q3 (by rw [← flags_nuw]; exact h))))
  case mul =>
    simp only [intBin, show (BinOp.mul == BinOp.mul) = true from rfl, ite_true]
    refine wp_bind (wp_bin e (by decide) fun r s1 h1 v1 => ?_)
    refine wp_if_obl e (fun s Q k => wp_noOvf e (wp_sextE e) (by decide) (F := (· * ·))
      (fun _ _ => rfl) k) fun s2 h2 p2 => ?_
    refine wp_if_obl e (fun s Q k => wp_noOvf e (wp_zextE e) (by decide) (F := (· * ·))
      (fun _ _ => rfl) k) fun s3 h3 p3 => ?_
    refine wp_pure (k r s3 (h1.trans (h2.trans h3)) fun g => ?_)
    have g2 := g.mono h3; have g1 := g2.mono h2
    have q2 := p2 g2; have q3 := p3 g; have e1 := v1 g1
    rw [e1] at q2 q3 ⊢
    exact binS_ok h0 hw (mul_spec _ _ _ (nsw.mpr q2) (nuw.mpr q3))
  case and =>
    simp only [intBin]
    exact wp_bin e (by decide) fun r s1 h1 v1 => k r s1 h1 fun g => by
      rw [v1 g]; exact binS_ok h0 hw rfl
  case or =>
    simp only [intBin]
    exact wp_bin e (by decide) fun r s1 h1 v1 => k r s1 h1 fun g => by
      rw [v1 g]; exact binS_ok h0 hw rfl
  case xor =>
    simp only [intBin]
    exact wp_bin e (by decide) fun r s1 h1 v1 => k r s1 h1 fun g => by
      rw [v1 g]; exact binS_ok h0 hw rfl
  case shl =>
    simp only [intBin]
    refine wp_bind (wp_shiftOk e fun s1 h1 o1 => ?_)
    refine wp_bind (wp_bin e (by decide) fun r s2 h2 v2 => ?_)
    refine wp_if_obl2 e (P := (r.val e.V w).sshiftRight' (y.val e.V w) = x.val e.V w) (fun s Q k => wp_bin e (by decide) fun t s3 h3 v3 =>
      wp_eqN e fun c s4 h4 v4 => k c s4 (h3.trans h4) fun g => by
        rw [v4 g, v3 (g.mono h4)]; try rfl) fun s3 h3 p3 => ?_
    refine wp_if_obl2 e (P := (r.val e.V w) >>> (y.val e.V w) = x.val e.V w) (fun s Q k => wp_bin e (by decide) fun t s3 h3 v3 =>
      wp_eqN e fun c s4 h4 v4 => k c s4 (h3.trans h4) fun g => by
        rw [v4 g, v3 (g.mono h4)]; try rfl) fun s4 h4 p4 => ?_
    refine wp_pure (k r s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)
    have g3 := g.mono h4; have g2 := g3.mono h3; have g1 := g2.mono h2
    have q3 := p3 g3; have q4 := p4 g; have e2 : r.val e.V w = x.val e.V w <<< y.val e.V w := v2 g2
    rw [e2] at q3 q4 ⊢
    exact binS_ok h0 hw (by
      show Except.ok (IntSpec.shl _ _ _) = _
      rw [IntObl.shl_value _ _ _ (o1 g1) (nsw.mpr q3) (nuw.mpr q4)])
  case lshr =>
    simp only [intBin, show (BinOp.lshr == BinOp.lshr) = true from rfl, ite_true]
    refine wp_bind (wp_shiftOk e fun s1 h1 o1 => ?_)
    refine wp_bind (wp_bin e (by decide) fun r s2 h2 v2 => ?_)
    refine wp_if_obl2 e (P := (r.val e.V w) <<< (y.val e.V w) = x.val e.V w) (fun s Q k => wp_bin e (by decide) fun t s3 h3 v3 =>
      wp_eqN e fun c s4 h4 v4 => k c s4 (h3.trans h4) fun g => by
        rw [v4 g, v3 (g.mono h4)]; try rfl) fun s3 h3 p3 => ?_
    refine wp_pure (k r s3 (h1.trans (h2.trans h3)) fun g => ?_)
    have g2 := g.mono h3; have g1 := g2.mono h2
    have q3 := p3 g; have e2 : r.val e.V w = x.val e.V w >>> y.val e.V w := v2 g2
    rw [e2] at q3 ⊢
    exact binS_ok h0 hw (by
      show Except.ok (IntSpec.lshr _ _ _) = _
      rw [IntObl.lshr_value _ _ _ (o1 g1) (exact.mpr q3)])
  case ashr =>
    simp only [intBin, show (BinOp.ashr == BinOp.lshr) = false from rfl, Bool.false_eq_true,
      ite_false]
    refine wp_bind (wp_shiftOk e fun s1 h1 o1 => ?_)
    refine wp_bind (wp_bin e (by decide) fun r s2 h2 v2 => ?_)
    refine wp_if_obl2 e (P := (r.val e.V w) <<< (y.val e.V w) = x.val e.V w) (fun s Q k => wp_bin e (by decide) fun t s3 h3 v3 =>
      wp_eqN e fun c s4 h4 v4 => k c s4 (h3.trans h4) fun g => by
        rw [v4 g, v3 (g.mono h4)]; try rfl) fun s3 h3 p3 => ?_
    refine wp_pure (k r s3 (h1.trans (h2.trans h3)) fun g => ?_)
    have g2 := g.mono h3; have g1 := g2.mono h2
    have q3 := p3 g; have e2 : r.val e.V w = (x.val e.V w).sshiftRight' (y.val e.V w) := v2 g2
    rw [e2] at q3 ⊢
    exact binS_ok h0 hw (by
      show Except.ok (IntSpec.ashr _ _ _) = _
      rw [IntObl.ashr_value _ _ _ (o1 g1) (exact.mpr q3)])
  case udiv =>
    simp only [intBin, show (BinOp.udiv == BinOp.udiv) = true from rfl, ite_true]
    refine wp_bind (wp_nonzero e fun s1 h1 o1 => ?_)
    refine wp_if_obl2 e (P := (x.val e.V w).umod (y.val e.V w) = BitVec.ofNat w 0) (fun s Q k => wp_bin e (by decide) fun t s3 h3 v3 =>
      wp_eqN e fun c s4 h4 v4 => k c s4 (h3.trans h4) fun g => by
        rw [v4 g, v3 (g.mono h4)]; try rfl) fun s2 h2 p2 => ?_
    refine wp_bin e (by decide) fun r s3 h3 v3 => k r s3 (h1.trans (h2.trans h3)) fun g => ?_
    have g2 := g.mono h3; have g1 := g2.mono h2
    rw [v3 g]
    exact binS_ok h0 hw (by
      simp only [binSpec]
      rw [Int.V.liftDiv_val (fun X => by simp [IntSpec.udiv])]
      exact IntObl.udiv_value _ _ _ (o1 g1) (exact.mpr (p2 g2)))
  case urem =>
    simp only [intBin, show (BinOp.urem == BinOp.udiv) = false from rfl, Bool.false_eq_true,
      ite_false]
    refine wp_bind (wp_nonzero e fun s1 h1 o1 => ?_)
    refine wp_bin e (by decide) fun r s3 h3 v3 => k r s3 (h1.trans h3) fun g => ?_
    rw [v3 g]
    exact binS_ok h0 hw (by
      simp only [binSpec]
      rw [Int.V.liftDiv_val (fun X => by simp [IntSpec.urem])]
      exact IntObl.urem_value _ _ (o1 (g.mono h3)))
  case sdiv =>
    simp only [intBin, show (BinOp.sdiv == BinOp.sdiv) = true from rfl, ite_true]
    refine wp_bind (wp_nonzero e fun s1 h1 o1 => ?_)
    refine wp_bind (wp_noSOvf e fun s5 h5 o5 => ?_)
    refine wp_if_obl2 e (P := (x.val e.V w).srem (y.val e.V w) = BitVec.ofNat w 0) (fun s Q k => wp_bin e (by decide) fun t s3 h3 v3 =>
      wp_eqN e fun c s4 h4 v4 => k c s4 (h3.trans h4) fun g => by
        rw [v4 g, v3 (g.mono h4)]; try rfl) fun s2 h2 p2 => ?_
    refine wp_bin e (by decide) fun r s3 h3 v3 =>
      k r s3 (h1.trans (h5.trans (h2.trans h3))) fun g => ?_
    have g2 := g.mono h3; have g5 := g2.mono h2; have g1 := g5.mono h5
    rw [v3 g]
    exact binS_ok h0 hw (by
      simp only [binSpec]
      rw [Int.V.liftDiv_val (fun X => by simp [IntSpec.sdiv])]
      exact IntObl.sdiv_value _ _ _ (o1 g1) (o5 g5) (exact.mpr (p2 g2)))
  case srem =>
    simp only [intBin, show (BinOp.srem == BinOp.sdiv) = false from rfl, Bool.false_eq_true,
      ite_false]
    refine wp_bind (wp_nonzero e fun s1 h1 o1 => ?_)
    refine wp_bind (wp_noSOvf e fun s5 h5 o5 => ?_)
    refine wp_bin e (by decide) fun r s3 h3 v3 => k r s3 (h1.trans (h5.trans h3)) fun g => ?_
    have g5 := g.mono h3; have g1 := g5.mono h5
    rw [v3 g]
    exact binS_ok h0 hw (by
      simp only [binSpec]
      rw [Int.V.liftDiv_val (fun X => by simp [IntSpec.srem])]
      exact IntObl.srem_value _ _ (o1 g1) (o5 g5))
  all_goals exact wp_unsup

theorem setWidth1 (b : Bool) : (BitVec.ofBool b).setWidth 1 = BitVec.ofBool b := by
  cases b <;> rfl

theorem wp_icmpN {p : ICmp} {w : Nat} {x y : Arg} {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' →
      r.val e.V 1 = BitVec.ofBool (IntSpec.icmp p (x.val e.V w) (y.val e.V w))) → Q r s') :
    Wp (icmpN p w x y) s Q := by
  cases p <;> simp only [icmpN]
  case eq =>
    exact wp_eqN e fun r s1 h1 v1 => k r s1 h1 fun g => val1_of_holds e (by
      rw [v1 g]; simp [IntSpec.icmp])
  case ne =>
    exact wp_bind (wp_eqN e fun a s1 h1 v1 => wp_not1 e fun r s2 h2 v2 =>
      k r s2 (h1.trans h2) fun g => val1_of_holds e (by
        rw [v2 g, v1 (g.mono h2)]; simp [IntSpec.icmp]))
  all_goals exact wp_cmp e (by decide) fun r s1 h1 v1 => k r s1 h1 fun g =>
    (v1 g).trans (setWidth1 _)

end IntOps

end AIRLean.Prove
