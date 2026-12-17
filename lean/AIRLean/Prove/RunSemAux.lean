import AIRLean.Prove.ExecSem
import AIRLean.Prove.Run

/-!
# Helpers for `RunSem`: the symbolic step extends the DAG

`step_grows`: a symbolic step that succeeds extends the DAG (`Dag.Sub`), whatever the node
values, and keeps the size of the register array of every thread it gives.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

set_option linter.unusedSimpArgs false

/-- `m` extends the DAG when it succeeds, and its result satisfies `Q`. -/
def SPres {α : Type} (m : SM α) (Q : α → Prop) : Prop :=
  ∀ ss a ss', m.run ss = .ok (a, ss') → ss.dag.Sub ss'.dag ∧ (∀ x ∈ ss.obls, x ∈ ss'.obls) ∧ Q a

namespace SPres

theorem pure' {α : Type} {Q : α → Prop} {a : α} (h : Q a) : SPres (pure a) Q := by
  intro ss b ss' e
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨Dag.Sub.refl _, fun _ h => h, h⟩

theorem bind' {α β : Type} {m : SM α} {f : α → SM β} {Q1 : α → Prop} {Q : β → Prop}
    (h1 : SPres m Q1) (h2 : ∀ a, Q1 a → SPres (f a) Q) : SPres (m >>= f) Q := by
  intro ss b ss' e
  simp only [StateT.run, bind, StateT.bind, Except.bind] at e
  split at e
  · cases e
  · rename_i r hr
    obtain ⟨a, s1⟩ := r
    obtain ⟨h1s, h1o, h1q⟩ := h1 ss a s1 hr
    obtain ⟨h2s, h2o, h2q⟩ := h2 a h1q s1 b ss' e
    exact ⟨h1s.trans h2s, fun x hx => h2o x (h1o x hx), h2q⟩

theorem bindT {α β : Type} {m : SM α} {f : α → SM β} {Q : β → Prop}
    (h1 : SPres m (fun _ => True)) (h2 : ∀ a, SPres (f a) Q) : SPres (m >>= f) Q :=
  bind' h1 fun a _ => h2 a

theorem throw' {α : Type} {Q : α → Prop} {e : String} : SPres (throw e : SM α) Q := by
  intro ss b ss' h
  simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, liftM, monadLift,
    MonadLift.monadLift, bind, Except.bind, Except.error] at h
  cases h

theorem mono {α : Type} {m : SM α} {Q Q' : α → Prop} (h : SPres m Q) (hq : ∀ a, Q a → Q' a) :
    SPres m Q' := fun ss a ss' e => let ⟨h1, h2, h3⟩ := h ss a ss' e; ⟨h1, h2, hq a h3⟩

theorem liftD' {f : Dag → Dag × Arg} (hf : ∀ d d' r, f d = (d', r) → d.Sub d') :
    SPres (liftD f) (fun _ => True) := by
  intro ss a ss' e
  simp only [liftD, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨hf _ _ _ rfl, fun _ h => h, trivial⟩

theorem oblige' {a : Arg} {why : String} : SPres (oblige a why) (fun _ => True) := by
  intro ss b ss' e
  unfold oblige at e
  split at e
  · exact (pure' (Q := fun _ => True) trivial) ss b ss' e
  · simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨Dag.Sub.refl _, fun x hx => Array.mem_push_of_mem _ hx, trivial⟩

theorem map' {α β : Type} {m : SM α} {f : α → β} {Q : β → Prop}
    (h : SPres m (fun a => Q (f a))) : SPres (f <$> m) Q := by
  rw [map_eq_pure_bind]
  exact bind' h fun a ha => pure' ha

theorem unsup' {α : Type} {Q : α → Prop} {e : String} : SPres (unsup e : SM α) Q := throw'

theorem mapM' {α β : Type} {f : α → SM β} (hf : ∀ a, SPres (f a) (fun _ => True)) :
    ∀ l : List α, SPres (l.mapM f) (fun _ => True)
  | [] => pure' trivial
  | a :: l => by
    simp only [List.mapM_cons]
    exact bindT (hf a) fun _ => bindT (mapM' hf l) fun _ => pure' trivial

theorem node' {n : Node} (h : n.op ≠ .var) : SPres (node n) (fun _ => True) :=
  liftD' fun _ _ _ e => (node_val h e).1
theorem bin' {op : Symb.Op} {w : Nat} {a b : Arg} (h : op ≠ .var) :
    SPres (bin op w a b) (fun _ => True) := liftD' fun _ _ _ e => (bin_val h e).1
theorem cmp' {op : Symb.Op} {w : Nat} {a b : Arg} (h : op ≠ .var) :
    SPres (cmp op w a b) (fun _ => True) := liftD' fun _ _ _ e => (cmp_val h e).1
theorem not1' {a : Arg} : SPres (not1 a) (fun _ => True) := liftD' fun _ _ _ e => (not1_val e).1
theorem and1' {a b : Arg} : SPres (and1 a b) (fun _ => True) :=
  liftD' fun _ _ _ e => (and1_val e).1
theorem eqN' {w : Nat} {a b : Arg} : SPres (eqN w a b) (fun _ => True) :=
  liftD' fun _ _ _ e => (eq_val e).1
theorem zext' {aw w : Nat} {a : Arg} : SPres (zext aw w a) (fun _ => True) :=
  liftD' fun _ _ _ e => (zext_val e).1
theorem sext' {aw w : Nat} {a : Arg} : SPres (sext aw w a) (fun _ => True) :=
  liftD' fun _ _ _ e => (sext_val e).1
theorem extract' {aw lo w : Nat} {a : Arg} : SPres (extract aw lo w a) (fun _ => True) :=
  liftD' fun _ _ _ e => (extract_val e).1
theorem ite' {w : Nat} {c a b : Arg} : SPres (ite w c a b) (fun _ => True) :=
  liftD' fun _ _ _ e => (ite_val e).1
theorem cond' {c : Prop} [Decidable c] {α : Type} {a b : SM α} {Q : α → Prop}
    (ha : SPres a Q) (hb : SPres b Q) : SPres (if c then a else b) Q := by
  by_cases h : c <;> simp [h, ha, hb]

theorem opq' {o : Opq} {a b c : Arg} : SPres (opq o a b c) (fun _ => True) :=
  liftD' fun _ _ _ e => (opaque_val e).1

end SPres

/-- One step of the `SPres` proofs. -/
macro "spres" : tactic => `(tactic| first
  | with_reducible exact SPres.throw'
  | with_reducible exact SPres.unsup'
  | with_reducible exact SPres.oblige'
  | with_reducible exact SPres.not1'
  | with_reducible exact SPres.and1'
  | with_reducible exact SPres.eqN'
  | with_reducible exact SPres.zext'
  | with_reducible exact SPres.sext'
  | with_reducible exact SPres.extract'
  | with_reducible exact SPres.ite'
  | with_reducible exact SPres.opq'
  | ((with_reducible refine SPres.bin' ?_); (repeat' split) <;> simp)
  | ((with_reducible refine SPres.cmp' ?_); (repeat' split) <;> simp)
  | with_reducible exact SPres.pure' trivial
  | with_reducible refine SPres.bindT ?_ fun _ => ?_
  | with_reducible apply SPres.map'
  | with_reducible refine SPres.cond' ?_ ?_
  | split)

theorem noOvf_pres {ext : Nat → Nat → Arg → SM Arg} (he : ∀ a b x, SPres (ext a b x) (fun _ => True))
    {op : Symb.Op} (hop : op ≠ .var) {w v : Nat} {x y r : Arg} :
    SPres (noOvf ext op w v x y r) (fun _ => True) := by
  unfold noOvf
  exact SPres.bindT (he _ _ _) fun _ => SPres.bindT (he _ _ _) fun _ => SPres.bindT (he _ _ _)
    fun _ => SPres.bindT (SPres.bin' hop) fun _ => SPres.eqN'

theorem intBin_pres {op : BinOp} {fl : Flags} {w : Nat} {x y : Arg} :
    SPres (intBin op fl w x y) (fun _ => True) := by
  unfold intBin
  dsimp only
  repeat' first
    | ((with_reducible refine noOvf_pres (fun _ _ _ => SPres.sext') ?_); (repeat' split) <;> simp)
    | ((with_reducible refine noOvf_pres (fun _ _ _ => SPres.zext') ?_); (repeat' split) <;> simp)
    | spres

theorem icmpN_pres {p : ICmp} {w : Nat} {x y : Arg} : SPres (icmpN p w x y) (fun _ => True) := by
  unfold icmpN
  repeat' spres

theorem fetchS_pres {regs : Array SV} {o : Opnd} : SPres (fetchS regs o) (fun _ => True) := by
  unfold fetchS
  repeat' spres

theorem defined_pres {v : SV} : SPres (defined v) (fun _ => True) := by
  unfold defined
  repeat' spres

theorem foldl_set_size (vs : List (Nat × SV)) : ∀ regs : Array SV,
    (vs.foldl (fun r dv => r.setIfInBounds dv.1 dv.2) regs).size = regs.size := by
  induction vs with
  | nil => intro _; rfl
  | cons dv vs ih => intro regs; simp only [List.foldl_cons]; rw [ih]; simp

theorem movesS_pres {regs : Array SV} {ms : List (Nat × Opnd)} :
    SPres (movesS regs ms) (fun r => r.size = regs.size) := by
  unfold movesS
  refine SPres.bindT (SPres.mapM' (fun _ => ?_) _) fun vs => SPres.pure' (foldl_set_size _ _)
  repeat' first | exact fetchS_pres | spres

theorem bind_jump {β : Type} {regs : Array SV} {ms : List (Nat × Opnd)} {mk : Array SV → STh}
    {h : STh → SM β} {Q : β → Prop}
    (hh : ∀ r : Array SV, r.size = regs.size → SPres (h (mk r)) Q) :
    SPres ((movesS regs ms >>= fun r => pure (mk r)) >>= h) Q :=
  SPres.bind' (Q1 := fun t => ∃ r : Array SV, r.size = regs.size ∧ t = mk r)
    (SPres.bind' movesS_pres fun r hr => SPres.pure' ⟨r, hr, rfl⟩)
    fun _ ⟨r, hr, e⟩ => e ▸ hh r hr

theorem gepRest_pres {L : Layout} : ∀ {t : Ty} {is : List SV},
    SPres (gepRest L t is) (fun _ => True)
  | t, [] => by unfold gepRest; spres
  | t, .int w x :: rest => by
    unfold gepRest
    repeat' first | exact gepRest_pres | spres
  | t, .flt _ _ :: rest => by unfold gepRest; spres
  | t, .ptr _ _ _ :: rest => by unfold gepRest; spres
  | t, .unset :: rest => by unfold gepRest; spres

theorem gepOff_pres {L : Layout} {t : Ty} {is : List SV} : SPres (gepOff L t is) (fun _ => True) := by
  unfold gepOff
  repeat' first | exact gepRest_pres | spres

theorem clampToWidth_pres {vw w2 : Nat} {ds : Bool} {v : Arg} :
    SPres (clampToWidth vw w2 ds v) (fun _ => True) := by
  unfold clampToWidth; repeat' spres

theorem extConvert_pres {c : Code} {rty : Ty} {name : String} {sat : Bool} {dk dt sk : String}
    {vs : List SV} {put : SV → SOut} {Q : SOut → Prop} (hq : ∀ v, Q (put v)) :
    SPres (extConvert c rty name sat dk dt sk vs put) Q := by
  unfold extConvert; dsimp only
  repeat' first
    | with_reducible exact SPres.pure' (hq _)
    | with_reducible exact clampToWidth_pres
    | spres

theorem extTail_pres {c : Code} {rty : Ty} {name : String} {vs : List SV}
    {put : SV → SOut} {Q : SOut → Prop} (hq : ∀ v, Q (put v)) :
    SPres (extTail c rty name vs put) Q := by
  unfold extTail; dsimp only
  repeat' first
    | with_reducible exact SPres.pure' (hq _)
    | with_reducible exact clampToWidth_pres
    | spres

theorem extMore_pres {c : Code} {rty : Ty} {name : String} {vs : List SV}
    {put : SV → SOut} {Q : SOut → Prop} (hq : ∀ v, Q (put v)) :
    SPres (extMore c rty name vs put) Q := by
  unfold extMore; dsimp only
  repeat' first
    | with_reducible exact SPres.pure' (hq _)
    | (with_reducible exact extTail_pres hq)
    | with_reducible exact clampToWidth_pres
    | spres

theorem castS_pres {c : Code} {op : CastOp} {src dst : Ty} {x : SV} {put : SV → SOut}
    {Q : SOut → Prop} (hq : ∀ v, Q (put v)) : SPres (castS c op src dst x put) Q := by
  unfold castS
  repeat' first | exact SPres.pure' (hq _) | spres

theorem ptrAddr_pres {al : Nat} {off : Arg} : SPres (ptrAddr al off) (fun _ => True) := by
  unfold ptrAddr; repeat' spres

theorem option_mapM_pres {α β : Type} {f : α → SM β} (hf : ∀ a, SPres (f a) (fun _ => True)) :
    ∀ o : Option α, SPres (o.mapM f) (fun _ => True)
  | none => SPres.pure' trivial
  | some a => SPres.bindT (hf a) fun _ => SPres.pure' trivial

theorem discard_pres {α : Type} {m : SM α} (h : SPres m (fun _ => True)) :
    SPres (discard m) (fun _ => True) := by
  show SPres (Functor.mapConst PUnit.unit m) _
  rw [map_const]
  exact SPres.map' h

set_option maxHeartbeats 800000 in
/-- **A step extends the DAG** and preserves obligations. -/
theorem step_grows {c : Code} {th : STh} : SPres (step c th) (fun _ => True) := by
  unfold step
  dsimp only
  repeat' first
    | (with_reducible refine bind_jump fun _ _ => ?_)
    | (with_reducible refine castS_pres fun _ => ?_)
    | (with_reducible refine extConvert_pres fun _ => ?_)
    | (with_reducible refine extMore_pres fun _ => ?_)
    | with_reducible exact intBin_pres
    | with_reducible exact icmpN_pres
    | with_reducible exact ptrAddr_pres
    | with_reducible exact fetchS_pres
    | with_reducible exact defined_pres
    | with_reducible exact gepOff_pres
    | with_reducible exact clampToWidth_pres
    | (with_reducible exact noOvf_pres (fun _ _ _ => SPres.sext') (by simp))
    | (with_reducible refine discard_pres ?_)
    | (with_reducible refine option_mapM_pres (fun _ => ?_) _)
    | (with_reducible refine SPres.mapM' (fun _ => ?_) _)
    | spres
    | (with_reducible refine SPres.pure' trivial)
  all_goals trivial

end AIRLean.Prove
