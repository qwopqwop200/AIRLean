import AIRLean.Prove.FloatBVSem
import AIRLean.Prove.Exec
import AIRLean.Prove.IntObl
import AIRLean.Prove.ProofUtil
import AIRLean.IR.CoreExec
import AIRLean.IR.EvalDomain

/-!
# Reasoning about prove mode's step monad

`Wp m s Q`: every successful run of `m : SM α` from `s` extends the state (`SLe`) and satisfies `Q`.
`WpG e m P`: `Good e`-guarded weakest precondition (`∀ s, Wp m s fun a s' => Good e s' → P a`),
backing `IR.CoreExec.BvLogic SM`, `proveBvOps_sound`, and `proveIntBinPolicy_sound` so `intBin`,
`icmpN`, `noOvf`, and integer casts inherit `IR.CoreExec`'s shared soundness proofs directly.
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
  · simpa using k fun h => nomatch h
  · cases p
    · simpa using wp_bind wp_unsup
    · simpa using k fun _ => rfl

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

/-! ## `Good`-guarded weakest precondition (`WpG`) & `CoreExec.BvLogic` -/

/-- State-independent `Good e`-guarded weakest precondition over `SM`. -/
def WpG (e : SEnv) {α : Type} (m : SM α) (P : α → Prop) : Prop :=
  ∀ s, Wp m s fun a s' => Good e s' → P a

namespace WpG
variable {e : SEnv}

theorem toWp {α : Type} {m : SM α} {P : α → Prop} (h : WpG e m P) {s : SS} {Q : α → SS → Prop}
    (k : ∀ a s', SLe s s' → (Good e s' → P a) → Q a s') : Wp m s Q := wp_mono (h s) k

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
    WpG e (m >>= f) Q := hm.seq fun a => (hf a).mono fun b hr hp => himpl a b hp hr

theorem if_unsupP {α β : Type} {c : Prop} [Decidable c] {msg : String} {A : SM α}
    {f : β → SM α} {P : α → Prop} (h : c → WpG e A P) :
    WpG e (if c then A else (Prove.unsup msg >>= f)) P := fun s => wp_if_unsupP fun hc => h hc s

theorem if_unsup {α β : Type} {b : Bool} {msg : String} {A : SM α}
    {f : β → SM α} {P : α → Prop} (h : b = true → WpG e A P) :
    WpG e (if b = true then A else (Prove.unsup msg >>= f)) P := if_unsupP h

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
  exact ⟨⟨h1, fun _ h => h⟩, k _ _ ⟨h1, fun _ h => h⟩ fun g => h2 g.1⟩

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
    WpG e (zext aw w a) fun r => r.val e.V w = (a.val e.V aw).setWidth w := wpg_dag_val e zext_val

theorem wpg_sext {aw w : Nat} {a : Arg} :
    WpG e (sext aw w a) fun r => r.val e.V w = (a.val e.V aw).signExtend w := wpg_dag_val e sext_val

theorem wpg_extract {aw lo w : Nat} {a : Arg} :
    WpG e (extract aw lo w a) fun r => r.val e.V w = (a.val e.V aw).extractLsb' lo w := wpg_dag_val e extract_val

theorem wpg_ite {w : Nat} {c a b : Arg} :
    WpG e (ite w c a b) fun r =>
      r.val e.V w = bif (c.val e.V 1).getLsbD 0 then a.val e.V w else b.val e.V w := wpg_dag_val e ite_val

theorem wpg_not1 {a : Arg} : WpG e (not1 a) fun r => holds e.V r ↔ ¬ holds e.V a := wpg_dag_val e not1_val
theorem wpg_and1 {a b : Arg} : WpG e (and1 a b) fun r => holds e.V r ↔ holds e.V a ∧ holds e.V b := wpg_dag_val e and1_val
theorem wpg_or1 {a b : Arg} : WpG e (or1 a b) fun r => holds e.V r ↔ holds e.V a ∨ holds e.V b := wpg_dag_val e or1_val
theorem wpg_eqN {w : Nat} {a b : Arg} : WpG e (eqN w a b) fun r => holds e.V r ↔ a.val e.V w = b.val e.V w := wpg_dag_val e eq_val

theorem wpg_opq {o : Opq} {a b c : Arg} :
    WpG e (opq o a b c) fun r =>
      (r.val e.V o.width).toNat = (o.evalA e.V a b c).toNat % 2 ^ o.width := wpg_dag_val e FloatBV.opq_val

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

/-! ## `CoreExec.BvLogic`, `proveBvOps_sound`, and `proveIntBinPolicy_sound` -/

section CoreExecInst
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Int.V (binSpec binS_eq)
variable (e : SEnv)

/-- `IR.CoreExec.BvLogic` instance for `Prove.SM` via `WpG`. -/
def smBvLogic : IR.CoreExec.BvLogic SM where
  Wp m P := WpG e m P
  wp_pure := WpG.pure
  wp_seq := WpG.seq
  wp_mono := WpG.mono

private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem proveBvOps_sound : proveBvOps.Sound (smBvLogic e) e.V where
  bin _ hn _ _ _ := wpg_bin e hn
  cmp _ hn _ _ _ := wpg_cmp e hn
  not1 _ := (wpg_not1 e).mono fun _ h => bool_eq_of_iff (by simpa [holds] using h)
  and1 _ _ := (wpg_and1 e).mono fun _ h => bool_eq_of_iff (by simpa [holds] using h)
  or1 _ _ := (wpg_or1 e).mono fun _ h => bool_eq_of_iff (by simpa [holds] using h)
  eqN _ _ _ := (wpg_eqN e).mono fun _ h => bool_eq_of_iff (by simpa [holds] using h)
  zext _ _ _ := wpg_zext e
  sext _ _ _ := wpg_sext e
  extract _ _ _ _ := wpg_extract e
  ite _ _ _ _ := wpg_ite e

/-- Result relation for `proveIntBinPolicy_sound`: concrete `binSpec` yields `.ok (.value (r.val V w))`. -/
def proveIntResOK (V : Nat → PBV) {w : Nat} (cf : Sem.R (Sem.PoisonOr (BitVec w))) (r : Arg) : Prop :=
  cf = .ok (.value (r.val V w))

theorem proveIntBinPolicy_sound :
    proveIntBinPolicy.Sound (smBvLogic e) e.V (proveIntResOK e.V) where
  retVal h := WpG.pure (by simp [proveIntResOK, h])
  guardSafe hc _ hk := (wpg_oblige e).seq fun _ => hk.mono fun _ hr ho => hr (hc.symm.trans ho)
  guardSafe2 hc1 hc2 _ hk := (wpg_oblige e).seq fun _ => (wpg_oblige e).seq fun _ =>
    hk.mono fun _ hr ho2 ho1 => hr (hc1.symm.trans ho1) (hc2.symm.trans ho2)
  guardDivFault {w x y signed k cf} _ _ _ hk := by
    refine (IR.CoreExec.divZeroCond_sound (proveBvOps_sound e) w y).seq fun _ =>
      (wpg_not1 e).seq fun _ => (wpg_oblige e).seq fun _ => ?_
    have hnzOf : ∀ {z nz : Arg}, (z.val e.V 1).getLsbD 0 = (y.val e.V w == 0#w) →
        (holds e.V nz ↔ ¬ holds e.V z) → holds e.V nz → y.val e.V w ≠ 0#w := fun {z _} hz hnot ho heq =>
      (hnot.mp ho) (by simp [holds, hz, heq])
    cases signed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk.mono fun _ hr ho hnot hz => hr (hnzOf hz hnot ho) fun h => nomatch h
    · simp only [↓reduceIte]
      refine (IR.CoreExec.sdivOvfCond_sound (proveBvOps_sound e) w x y).seq fun _ =>
        (wpg_not1 e).seq fun _ => (wpg_oblige e).seq fun _ =>
        hk.mono fun _ hr ho2 hnot2 hov ho1 hnot1 hz => hr (hnzOf hz hnot1 ho1) fun _ ⟨hx, hy⟩ =>
          (hnot2.mp ho2) (by simp [holds, hov, hx, hy])
  unsup := WpG.unsup

theorem setWidth1 (b : Bool) : (BitVec.ofBool b).setWidth 1 = BitVec.ofBool b := by
  cases b <;> rfl

theorem sadd_exact {w : Nat} (X Y : BitVec w)
    (h : X.signExtend (w + 1) + Y.signExtend (w + 1) = (X + Y).signExtend (w + 1)) :
    (X + Y).toInt = X.toInt + Y.toInt := by
  have h2 := congrArg BitVec.toInt h
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)] at h2
  have hX1 := BitVec.le_two_mul_toInt (x := X); have hX2 := BitVec.two_mul_toInt_lt (x := X)
  have hY1 := BitVec.le_two_mul_toInt (x := Y); have hY2 := BitVec.two_mul_toInt_lt (x := Y)
  have hpow : ((2 ^ (w + 1) : Nat) : Int) = 2 * 2 ^ w := by rw [Nat.pow_succ]; push_cast; omega
  rw [Int.bmod_eq_of_le (by omega) (by omega)] at h2; exact h2.symm

theorem wpg_noOvf {signed : Bool} {op : Symb.Op} (hn : op ≠ .var) {w v : Nat}
    {F : BitVec v → BitVec v → BitVec v}
    (hop : ∀ a b, ({ op, w := v, a, b } : Node).sem 0 (fun _ => 0) e.V = F (a.val e.V v) (b.val e.V v))
    (x y r : Arg) :
    WpG e (noOvf signed op w v x y r) fun c =>
      holds e.V c ↔
        if signed then F ((x.val e.V w).signExtend v) ((y.val e.V w).signExtend v) = (r.val e.V w).signExtend v
        else F ((x.val e.V w).setWidth v) ((y.val e.V w).setWidth v) = (r.val e.V w).setWidth v :=
  (IR.CoreExec.noOvfCond_sound (proveBvOps_sound e) signed op hn w v x y r F hop).mono fun _ h => by
    unfold holds; rw [h]; cases signed <;> simp

theorem wpg_intBin {op : BinOp} {fl : Flags} {w : Nat} {x y : Arg} (h0 : 0 < w) (hw : w ≤ 64) :
    WpG e (intBin op fl w x y) fun r =>
      Int.V.binS op (Concrete.intFlags fl) w (u64 (x.val e.V w)) (u64 (y.val e.V w)) =
        .ok (.int w (u64 (r.val e.V w))) :=
  (IR.CoreExec.intBinCore_sound (proveBvOps_sound e) (proveIntBinPolicy_sound e) op fl h0 x y).mono fun _ h => by
    rw [binS_eq h0 hw, h]; rfl

theorem wpg_icmpN {p : ICmp} {w : Nat} {x y : Arg} :
    WpG e (icmpN p w x y) fun r =>
      r.val e.V 1 = BitVec.ofBool (IntSpec.icmp p (x.val e.V w) (y.val e.V w)) :=
  IR.CoreExec.icmpCore_sound (proveBvOps_sound e) p w x y

end CoreExecInst

end AIRLean.Prove
