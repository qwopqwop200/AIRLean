import AIRLean.Prove.ExecSem
import AIRLean.Prove.Run

/-!
# Helpers for `RunSem`: the symbolic step extends the DAG

`step_grows`: a symbolic step that succeeds extends the DAG (`Dag.Sub`), whatever the node
values, and keeps the size of the register array of every thread it gives.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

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
  simp only [StateT.run, throw, throwThe, MonadExceptOf.throw] at h
  cases h

private theorem bind_throw' {α β : Type} {e : String} {f : α → SM β} {Q : β → Prop} :
    SPres ((throw e : SM α) >>= f) Q :=
  bind' (Q1 := fun _ => False) throw' fun _ h => h.elim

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

private theorem bind_unsup' {α : Type} {β : Type} {e : String} {f : α → SM β} {Q : β → Prop} :
    SPres ((unsup e : SM α) >>= f) Q := bind_throw'

theorem mapM' {α β : Type} {f : α → SM β} (hf : ∀ a, SPres (f a) (fun _ => True)) :
    ∀ l : List α, SPres (l.mapM f) (fun _ => True)
  | [] => pure' trivial
  | a :: l => by
    simp only [List.mapM_cons]
    exact bindT (hf a) fun _ => bindT (mapM' hf l) fun _ => pure' trivial

theorem mapM_all {α β : Type} {f : α → SM β} {P : β → Prop} (hf : ∀ a, SPres (f a) P) :
    ∀ l : List α, SPres (l.mapM f) (fun bs => ∀ b ∈ bs, P b)
  | [] => pure' (by simp)
  | a :: l => by
    simp only [List.mapM_cons]
    exact bind' (hf a) fun b hb => bind' (mapM_all hf l) fun bs hbs =>
      pure' fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h
        · exact hb
        · exact hbs x h

theorem bind_mapM_all {α β γ : Type} {f : α → SM β} {l : List α} {P : β → Prop}
    {g : List β → SM γ} {Q : γ → Prop}
    (hf : ∀ a, SPres (f a) P) (hg : ∀ bs, (∀ b ∈ bs, P b) → SPres (g bs) Q) :
    SPres (l.mapM f >>= g) Q :=
  bind' (mapM_all hf l) hg

theorem foldlM' {α β : Type} {f : β → α → SM β} (hf : ∀ b a, SPres (f b a) (fun _ => True)) :
    ∀ (l : List α) (b : β), SPres (l.foldlM f b) (fun _ => True)
  | [], _ => pure' trivial
  | a :: l, b => by
    simp only [List.foldlM_cons]
    exact bindT (hf b a) fun b' => foldlM' hf l b'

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

private theorem dcond' {c : Prop} [Decidable c] {α : Type}
    {a : c → SM α} {b : ¬c → SM α} {Q : α → Prop}
    (ha : ∀ h, SPres (a h) Q) (hb : ∀ h, SPres (b h) Q) : SPres (dite c a b) Q := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem pureT' {α : Type} {a : α} : SPres (pure a) (fun _ => True) := pure' trivial

private theorem cond_nested_unsup' {c1 c2 : Prop} [Decidable c1] [Decidable c2]
    {α β : Type} {e : String} {a : α} {jp : α → SM β} {Q : β → Prop}
    (hjp : SPres (jp a) Q) :
    SPres (if c1 then (if c2 then jp a else (unsup e : SM α) >>= jp) else jp a) Q :=
  cond' (cond' hjp bind_unsup') hjp

private theorem ne_var_ite' {c : Prop} [Decidable c] {a b : Symb.Op}
    (ha : a ≠ .var) (hb : b ≠ .var) : (if c then a else b) ≠ .var := by
  split <;> assumption

theorem opq' {o : Opq} {a b c : Arg} : SPres (opq o a b c) (fun _ => True) :=
  liftD' fun _ _ _ e => (FloatBV.opq_val e).1

end SPres

local macro "spres_ne_var" : tactic => `(tactic| first
  | exact Symb.Op.noConfusion
  | (refine SPres.ne_var_ite' ?_ ?_ <;> exact Symb.Op.noConfusion)
  | ((repeat' split) <;> exact Symb.Op.noConfusion))

/-- Core monadic combinators for `SPres` (used where no primitive DAG leaf ops appear). -/
local macro "spres_comb" : tactic => `(tactic| first
  | with_reducible exact SPres.bind_unsup'
  | with_reducible refine SPres.bindT ?_ fun _ => ?_
  | with_reducible refine SPres.cond' ?_ ?_
  | with_reducible exact SPres.unsup'
  | with_reducible exact SPres.pureT')

/-- One non-splitting step of the `SPres` proofs (combinators before DAG leaves). -/
local macro "spres_step" : tactic => `(tactic| first
  | spres_comb
  | with_reducible exact SPres.oblige'
  | with_reducible exact SPres.ite'
  | ((with_reducible refine SPres.bin' ?_); spres_ne_var)
  | ((with_reducible refine SPres.cmp' ?_); spres_ne_var)
  | with_reducible exact SPres.opq'
  | with_reducible exact SPres.eqN'
  | with_reducible exact SPres.not1'
  | with_reducible exact SPres.and1'
  | with_reducible exact SPres.zext'
  | with_reducible exact SPres.sext'
  | with_reducible exact SPres.extract')

/-- One step of the `SPres` proofs. -/
macro "spres" : tactic => `(tactic| first
  | spres_step
  | with_reducible exact SPres.bind_throw'
  | with_reducible exact SPres.throw'
  | with_reducible refine SPres.dcond' (fun _ => ?_) (fun _ => ?_)
  | with_reducible apply SPres.map'
  | split)

theorem noOvf_pres {ext : Nat → Nat → Arg → SM Arg} (he : ∀ a b x, SPres (ext a b x) (fun _ => True))
    {op : Symb.Op} (hop : op ≠ .var) {w v : Nat} {x y r : Arg} :
    SPres (noOvf ext op w v x y r) (fun _ => True) := by
  unfold noOvf
  exact SPres.bindT (he _ _ _) fun _ => SPres.bindT (he _ _ _) fun _ => SPres.bindT (he _ _ _)
    fun _ => SPres.bindT (SPres.bin' hop) fun _ => SPres.eqN'

theorem intBin_pres {op : BinOp} {fl : Flags} {w : Nat} {x y : Arg} :
    SPres (intBin op fl w x y) (fun _ => True) := by
  cases op <;> (
    unfold intBin; dsimp only
    repeat' first
      | spres_step
      | ((with_reducible refine noOvf_pres (fun _ _ _ => SPres.sext') ?_); spres_ne_var)
      | ((with_reducible refine noOvf_pres (fun _ _ _ => SPres.zext') ?_); spres_ne_var)
      | split)

theorem icmpN_pres {p : ICmp} {w : Nat} {x y : Arg} : SPres (icmpN p w x y) (fun _ => True) := by
  cases p <;> unfold icmpN <;> repeat' spres_step

theorem fetchS_pres {regs : Array SV} {o : Opnd} : SPres (fetchS regs o) (fun _ => True) := by
  cases o with
  | reg _ => exact SPres.pure' trivial
  | const v =>
    unfold fetchS
    dsimp only
    cases SV.ofVal v
    · exact SPres.unsup'
    · exact SPres.pure' trivial

theorem defined_pres {v : SV} : SPres (defined v) (fun _ => True) :=
  SPres.cond' SPres.unsup' (SPres.pure' trivial)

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
  | t, .vec _ :: rest => by unfold gepRest; spres
  | t, .agg _ :: rest => by unfold gepRest; spres
  | t, .unset :: rest => by unfold gepRest; spres

theorem gepOff_pres {L : Layout} {t : Ty} {is : List SV} : SPres (gepOff L t is) (fun _ => True) := by
  unfold gepOff
  repeat' first | exact gepRest_pres | spres

theorem clampToWidth_pres {vw w2 : Nat} {ds : Bool} {v : Arg} :
    SPres (clampToWidth vw w2 ds v) (fun _ => True) := by
  unfold clampToWidth; repeat' spres

mutual
theorem iteSV_pres {c : Arg} : ∀ (x y : SV), SPres (iteSV c x y) (fun _ => True)
  | .int w x, .int w' y => by unfold iteSV; repeat' spres
  | .flt k x, .flt k' y => by unfold iteSV; repeat' spres
  | .ptr as al x, .ptr as' al' y => by unfold iteSV; repeat' spres
  | .vec xs, .vec ys => by
    unfold iteSV; dsimp only
    repeat' first | exact iteSVList_pres xs ys | spres
  | .agg xs, .agg ys => by
    unfold iteSV; dsimp only
    repeat' first | exact iteSVList_pres xs ys | spres
  | .int _ _, .flt _ _ | .int _ _, .ptr _ _ _ | .int _ _, .vec _ | .int _ _, .agg _ | .int _ _, .unset
  | .flt _ _, .int _ _ | .flt _ _, .ptr _ _ _ | .flt _ _, .vec _ | .flt _ _, .agg _ | .flt _ _, .unset
  | .ptr _ _ _, .int _ _ | .ptr _ _ _, .flt _ _ | .ptr _ _ _, .vec _ | .ptr _ _ _, .agg _ | .ptr _ _ _, .unset
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .agg _, .int _ _ | .agg _, .flt _ _ | .agg _, .ptr _ _ _ | .agg _, .vec _ | .agg _, .unset
  | .unset, _ => by unfold iteSV; spres

theorem iteSVList_pres {c : Arg} : ∀ (xs ys : List SV), SPres (iteSV.iteSVList c xs ys) (fun _ => True)
  | [], [] => by unfold iteSV.iteSVList; exact SPres.pure' trivial
  | x :: xs, y :: ys => by
    unfold iteSV.iteSVList
    exact SPres.bindT (iteSV_pres x y) fun _ => SPres.bindT (iteSVList_pres xs ys) fun _ => SPres.pure' trivial
  | [], _ :: _ | _ :: _, [] => by unfold iteSV.iteSVList; exact SPres.unsup'
end

theorem zipWithM2_pres {α β γ : Type} {f : α → β → SM γ}
    (hf : ∀ a b, SPres (f a b) (fun _ => True)) :
    ∀ xs ys, SPres (zipWithM2 f xs ys) (fun _ => True)
  | [], [] => SPres.pure' trivial
  | x :: xs, y :: ys => by
    unfold zipWithM2
    exact SPres.bindT (hf x y) fun _ => SPres.bindT (zipWithM2_pres hf xs ys) fun _ => SPres.pure' trivial
  | [], _ :: _ | _ :: _, [] => SPres.unsup'

theorem zipWithM3_pres {α β γ δ : Type} {f : α → β → γ → SM δ}
    (hf : ∀ a b c, SPres (f a b c) (fun _ => True)) :
    ∀ xs ys zs, SPres (zipWithM3 f xs ys zs) (fun _ => True)
  | [], [], [] => SPres.pure' trivial
  | x :: xs, y :: ys, z :: zs => by
    unfold zipWithM3
    exact SPres.bindT (hf x y z) fun _ => SPres.bindT (zipWithM3_pres hf xs ys zs) fun _ => SPres.pure' trivial
  | [], [], _ :: _ | [], _ :: _, [] | [], _ :: _, _ :: _
  | _ :: _, [], [] | _ :: _, [], _ :: _ | _ :: _, _ :: _, [] => SPres.unsup'

theorem extractSV_pres : ∀ (v : SV) (idx : List Nat), SPres (extractSV v idx) (fun _ => True)
  | _, [] => SPres.pure' trivial
  | .agg fs, i :: is => by
    unfold extractSV
    cases fs[i]? with
    | none => exact SPres.unsup'
    | some f => exact extractSV_pres f is
  | .int _ _, _ :: _ | .flt _ _, _ :: _ | .ptr _ _ _, _ :: _ | .vec _, _ :: _ | .unset, _ :: _ =>
    SPres.unsup'

theorem insertSV_pres : ∀ (v : SV) (idx : List Nat) (e : SV), SPres (insertSV v idx e) (fun _ => True)
  | _, [], _ => SPres.pure' trivial
  | .agg fs, i :: is, e => by
    unfold insertSV
    split
    · exact SPres.bindT (insertSV_pres _ is e) fun _ => SPres.pure' trivial
    · exact SPres.unsup'
  | .int _ _, _ :: _, _ | .flt _ _, _ :: _, _ | .ptr _ _ _, _ :: _, _
  | .vec _, _ :: _, _ | .unset, _ :: _, _ => SPres.unsup'

theorem shuffleSV_pres {as bs : List SV} {sh : Shuf} : SPres (shuffleSV as bs sh) (fun _ => True) := by
  unfold shuffleSV
  repeat' first
    | spres_comb
    | with_reducible refine SPres.dcond' (fun _ => ?_) (fun _ => ?_)
    | (with_reducible refine SPres.mapM' (fun _ => ?_) _)
    | split

theorem bytesOfSM_pres {aw n : Nat} {x : Arg} : SPres (bytesOfSM aw n x) (fun _ => True) := by
  unfold bytesOfSM
  refine SPres.mapM' (fun _ => ?_) _
  repeat' spres_step

theorem concatBytesSM_pres : ∀ (bs : List Arg), SPres (concatBytesSM bs) (fun _ => True)
  | [] => SPres.pure' trivial
  | [_] => SPres.pure' trivial
  | _ :: b :: rest => by
    unfold concatBytesSM
    exact SPres.bindT (concatBytesSM_pres (b :: rest)) fun _ =>
      SPres.liftD' fun _ _ _ e => (concat_val e).1

theorem encodeFlatSM_pres {L : Layout} {ty : Ty} {x : SV} : SPres (encodeFlatSM L ty x) (fun _ => True) := by
  unfold encodeFlatSM
  repeat' first
    | spres_step
    | with_reducible exact bytesOfSM_pres
    | (with_reducible refine SPres.mapM' (fun _ => ?_) _)
    | split

theorem decodeFlatSM_pres {L : Layout} {ty : Ty} {bs : List Arg} :
    SPres (decodeFlatSM L ty bs) (fun _ => True) := by
  unfold decodeFlatSM
  repeat' first
    | spres_step
    | with_reducible exact concatBytesSM_pres _
    | (with_reducible refine SPres.mapM' (fun _ => ?_) _)
    | split

theorem castScalar_pres {c : Code} {op : CastOp} {src dst : Ty} {x : SV} :
    SPres (castScalar c op src dst x) (fun _ => True) := by
  cases op <;> (unfold castScalar; dsimp only; repeat' spres)

theorem castS_pres {c : Code} {op : CastOp} {src dst : Ty} {x : SV} {put : SV → SOut}
    {Q : SOut → Prop} (hq : ∀ v, Q (put v)) : SPres (castS c op src dst x put) Q := by
  unfold castS
  repeat' first
    | spres_step
    | with_reducible exact SPres.pure' (hq _)
    | with_reducible exact encodeFlatSM_pres
    | with_reducible exact decodeFlatSM_pres
    | with_reducible exact castScalar_pres
    | (with_reducible refine SPres.mapM' (fun _ => ?_) _)
    | split

theorem extConvertVal_pres {c : Code} {rty : Ty} {name : String} {sat : Bool} {dk dt sk : String}
    {vs : List SV} : SPres (extConvertVal c rty name sat dk dt sk vs) (fun _ => True) := by
  unfold extConvertVal
  split
  · split
    · exact SPres.cond' (SPres.bindT SPres.opq' fun _ => SPres.pureT') SPres.bind_unsup'
    · exact SPres.unsup'
  · split
    · exact SPres.cond' (SPres.bindT SPres.opq' fun _ => SPres.pureT') SPres.bind_unsup'
    · exact SPres.unsup'
  · split
    · exact SPres.cond' (SPres.bindT SPres.opq' fun _ => SPres.pureT') SPres.bind_unsup'
    · exact SPres.unsup'
  · split
    · refine SPres.cond' ?_ SPres.bind_unsup'
      refine SPres.cond' ?_ (SPres.cond' SPres.pureT' (SPres.cond' ?_ (SPres.bindT SPres.extract' fun _ => SPres.pureT')))
      · exact SPres.cond' (SPres.bindT SPres.sext' fun _ => SPres.bindT clampToWidth_pres fun _ => SPres.pureT')
          (SPres.bindT SPres.zext' fun _ => SPres.bindT clampToWidth_pres fun _ => SPres.pureT')
      · exact SPres.cond' (SPres.bindT SPres.sext' fun _ => SPres.pureT')
          (SPres.bindT SPres.zext' fun _ => SPres.pureT')
    · exact SPres.unsup'
  · exact SPres.unsup'

theorem extTailVal_pres {c : Code} {rty : Ty} {name : String} {vs : List SV} :
    SPres (extTailVal c rty name vs) (fun _ => True) := by
  unfold extTailVal
  split
  · exact SPres.cond'
      (SPres.bindT (SPres.cmp' (SPres.ne_var_ite' Symb.Op.noConfusion Symb.Op.noConfusion)) fun _ =>
        SPres.cond' (SPres.bindT SPres.ite' fun _ => SPres.pureT') (SPres.bindT SPres.ite' fun _ => SPres.pureT'))
      SPres.bind_unsup'
  · split
    · exact SPres.cond' (SPres.bindT SPres.opq' fun _ => SPres.pureT') SPres.bind_unsup'
    · exact SPres.unsup'
  · split
    · exact SPres.cond' (SPres.bindT SPres.opq' fun _ => SPres.pureT') SPres.bind_unsup'
    · exact SPres.unsup'
  · split
    · exact SPres.cond' (SPres.bindT SPres.opq' fun _ => SPres.pureT') SPres.bind_unsup'
    · exact SPres.unsup'
  · exact SPres.unsup'

theorem extMoreVal_pres {c : Code} {rty : Ty} {name : String} {vs : List SV} :
    SPres (extMoreVal c rty name vs) (fun _ => True) := by
  unfold extMoreVal
  have hcmps : ∀ s : Bool, (if s = true then Symb.Op.slt else .ult) ≠ .var :=
    fun _ => SPres.ne_var_ite' Symb.Op.noConfusion Symb.Op.noConfusion
  split
  · -- median3Of
    split
    · exact SPres.cond'
        (SPres.bindT (SPres.cmp' (hcmps _)) fun _ =>
          SPres.bindT SPres.ite' fun _ => SPres.bindT SPres.ite' fun _ =>
          SPres.bindT (SPres.cmp' (hcmps _)) fun _ => SPres.bindT SPres.ite' fun _ =>
          SPres.bindT (SPres.cmp' (hcmps _)) fun _ => SPres.bindT SPres.ite' fun _ => SPres.pureT')
        SPres.bind_unsup'
    · exact SPres.unsup'
  · refine SPres.cond' ?_ (SPres.cond' ?_ ?_)
    · -- isRotate
      split
      · exact SPres.cond'
          (SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ => SPres.pureT')
          SPres.bind_unsup'
      · exact SPres.unsup'
    · -- isLlvmAbs
      split
      · refine SPres.cond' ?_ SPres.bind_unsup'
        refine SPres.cond'
          (SPres.bindT SPres.eqN' fun _ => SPres.bindT SPres.not1' fun _ => SPres.bindT SPres.oblige' fun _ => ?_) ?_
        all_goals
          exact SPres.bindT (SPres.cmp' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT SPres.ite' fun _ => SPres.pureT'
      · exact SPres.unsup'
    · split
      · -- satArithOf
        split
        · exact SPres.cond'
            (SPres.cond'
              (SPres.bindT SPres.sext' fun _ => SPres.bindT SPres.sext' fun _ =>
                SPres.bindT (SPres.bin' (SPres.ne_var_ite' Symb.Op.noConfusion Symb.Op.noConfusion)) fun _ =>
                SPres.bindT clampToWidth_pres fun _ => SPres.pureT')
              (SPres.cond'
                (SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
                  SPres.bindT (SPres.cmp' Symb.Op.noConfusion) fun _ =>
                  SPres.bindT SPres.ite' fun _ => SPres.pureT')
                (SPres.bindT (SPres.cmp' Symb.Op.noConfusion) fun _ =>
                  SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
                  SPres.bindT SPres.ite' fun _ => SPres.pureT')))
            SPres.bind_unsup'
        · exact SPres.unsup'
      · split
        · -- haddOf
          split
          · refine SPres.cond' ?_ SPres.bind_unsup'
            refine SPres.cond' (SPres.bindT SPres.sext' fun _ => ?_) (SPres.bindT SPres.zext' fun _ => ?_)
            all_goals
              refine SPres.cond' (SPres.bindT SPres.sext' fun _ => ?_) (SPres.bindT SPres.zext' fun _ => ?_)
            all_goals
              refine SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
                SPres.cond' (SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ => ?_)
                  (SPres.bindT SPres.pureT' fun _ => ?_)
            all_goals
              exact SPres.bindT (SPres.bin' (SPres.ne_var_ite' Symb.Op.noConfusion Symb.Op.noConfusion)) fun _ =>
                SPres.bindT SPres.extract' fun _ => SPres.pureT'
          · exact SPres.unsup'
        · split
          · -- mulHiOf
            split
            · refine SPres.cond' ?_ SPres.bind_unsup'
              refine SPres.cond' (SPres.bindT SPres.sext' fun _ => ?_) (SPres.bindT SPres.zext' fun _ => ?_)
              all_goals
                refine SPres.cond' (SPres.bindT SPres.sext' fun _ => ?_) (SPres.bindT SPres.zext' fun _ => ?_)
              all_goals
                exact SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
                  SPres.bindT SPres.extract' fun _ => SPres.pureT'
            · refine SPres.cond' ?_ SPres.bind_unsup'
              refine SPres.cond' (SPres.bindT SPres.sext' fun _ => ?_) (SPres.bindT SPres.zext' fun _ => ?_)
              all_goals
                refine SPres.cond' (SPres.bindT SPres.sext' fun _ => ?_) (SPres.bindT SPres.zext' fun _ => ?_)
              all_goals
                exact SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
                  SPres.bindT SPres.extract' fun _ =>
                  SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ => SPres.pureT'
            · exact SPres.unsup'
          · refine SPres.cond' ?_ extTailVal_pres
            split
            · exact SPres.cond'
                (SPres.bindT SPres.eqN' fun _ => SPres.bindT SPres.not1' fun _ =>
                  SPres.bindT SPres.ite' fun _ => SPres.pureT')
                SPres.bind_unsup'
            · exact SPres.unsup'

theorem extPureScalar_pres {c : Code} {rty : Ty} {name : String} {vs : List SV} :
    SPres (extPureScalar c rty name vs) (fun _ => True) := by
  unfold extPureScalar
  have hcmps : ∀ s : Bool, (if s = true then Symb.Op.slt else .ult) ≠ .var :=
    fun _ => SPres.ne_var_ite' Symb.Op.noConfusion Symb.Op.noConfusion
  refine SPres.cond' ?_ ?_
  · -- isFma
    split
    · exact SPres.cond' (SPres.bindT SPres.opq' fun _ => SPres.pureT') SPres.bind_unsup'
    · exact SPres.unsup'
  · split
    · -- funnelOf
      split
      · exact SPres.cond'
          (SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
            SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ => SPres.pureT')
          SPres.bind_unsup'
      · exact SPres.unsup'
    · refine SPres.cond' ?_ ?_
      · -- isExpect
        split
        · exact SPres.cond' SPres.pureT' SPres.bind_unsup'
        · exact SPres.unsup'
      · split
        · -- clampOf
          split
          · exact SPres.cond'
              (SPres.bindT (SPres.cmp' (hcmps _)) fun _ =>
                SPres.bindT SPres.ite' fun _ =>
                SPres.bindT (SPres.cmp' (hcmps _)) fun _ =>
                SPres.bindT SPres.ite' fun _ => SPres.pureT')
              SPres.bind_unsup'
          · exact SPres.unsup'
        · split
          · -- minmax3Of
            split
            · refine SPres.cond' (SPres.bindT (SPres.cmp' (hcmps _)) fun _ => ?_) SPres.bind_unsup'
              refine SPres.cond' (SPres.bindT SPres.ite' fun _ => ?_) (SPres.bindT SPres.ite' fun _ => ?_)
              all_goals
                exact SPres.bindT (SPres.cmp' (hcmps _)) fun _ =>
                  SPres.cond' (SPres.bindT SPres.ite' fun _ => SPres.pureT')
                    (SPres.bindT SPres.ite' fun _ => SPres.pureT')
            · exact SPres.unsup'
          · split
            · -- airAbsOf
              split
              · exact SPres.cond'
                  (SPres.cond'
                    (SPres.bindT (SPres.cmp' Symb.Op.noConfusion) fun _ =>
                      SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
                      SPres.bindT SPres.ite' fun _ => SPres.pureT')
                    SPres.pureT')
                  SPres.bind_unsup'
              · exact SPres.unsup'
            · split
              · -- absDiffOf
                split
                · exact SPres.cond'
                    (SPres.bindT (SPres.cmp' (hcmps _)) fun _ =>
                      SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
                      SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
                      SPres.bindT SPres.ite' fun _ => SPres.pureT')
                    SPres.bind_unsup'
                · exact SPres.unsup'
              · split
                · exact extConvertVal_pres
                · exact extMoreVal_pres

theorem extPure_pres {c : Code} {rty : Ty} {name : String} {vs : List SV} :
    SPres (extPure c rty name vs) (fun _ => True) := by
  unfold extPure
  split
  · exact extPureScalar_pres
  · refine SPres.cond' SPres.bind_unsup' (SPres.cond' SPres.bind_unsup' (SPres.cond' SPres.bind_unsup' ?_))
    split
    · refine SPres.cond' (SPres.cond' ?_ SPres.bind_unsup') SPres.bind_unsup'
      split
      · exact SPres.bindT (SPres.mapM' (fun _ => extPureScalar_pres) _) fun _ => SPres.pureT'
      · exact SPres.unsup'
    · exact SPres.unsup'

theorem ptrAddr_pres {al : Nat} {off : Arg} : SPres (ptrAddr al off) (fun _ => True) := by
  unfold ptrAddr; repeat' spres

theorem udivSafeLane_pres {op : BinOp} {sv : SV} :
    SPres (udivSafeLane op sv) (fun _ => True) := by
  unfold udivSafeLane; repeat' spres

theorem udivSafeLanes_pres {op : BinOp} : ∀ (xs : List SV),
    SPres (udivSafeLanes op xs) (fun _ => True)
  | [] => SPres.pure' trivial
  | _ :: xs => SPres.bindT udivSafeLane_pres fun _ => udivSafeLanes_pres xs

theorem checkIbinNote_pres {note : UInt8} {op : BinOp} {sx : SV} :
    SPres (checkIbinNote note op sx) (fun _ => True) := by
  unfold checkIbinNote
  repeat' first
    | spres_step
    | with_reducible exact udivSafeLanes_pres _
    | with_reducible exact udivSafeLane_pres
    | split

theorem ibinScalar_pres {op : BinOp} {fl : Flags} {x y : SV} :
    SPres (ibinScalar op fl x y) (fun _ => True) := by
  unfold ibinScalar
  repeat' first | spres_step | with_reducible exact intBin_pres | split

theorem icmpScalar_pres {p : ICmp} {x y : SV} :
    SPres (icmpScalar p x y) (fun _ => True) := by
  unfold icmpScalar
  repeat' first | spres_step | with_reducible exact icmpN_pres | with_reducible exact ptrAddr_pres | split

theorem fbinScalar_pres {c : Code} {f : Float.FBin} {k : FKind} {x y : SV} :
    SPres (fbinScalar c f k x y) (fun _ => True) := by
  unfold fbinScalar; repeat' spres

theorem fnegScalar_pres {k : FKind} {x : SV} :
    SPres (fnegScalar k x) (fun _ => True) := by
  unfold fnegScalar; repeat' spres

theorem fcmpScalar_pres {c : Code} {p : FCmp} {k : FKind} {x y : SV} :
    SPres (fcmpScalar c p k x y) (fun _ => True) := by
  unfold fcmpScalar; repeat' spres

theorem option_mapM_pres {α β : Type} {f : α → SM β} (hf : ∀ a, SPres (f a) (fun _ => True)) :
    ∀ o : Option α, SPres (o.mapM f) (fun _ => True)
  | none => SPres.pure' trivial
  | some a => SPres.bindT (hf a) fun _ => SPres.pure' trivial

theorem discard_pres {α : Type} {m : SM α} (h : SPres m (fun _ => True)) :
    SPres (discard m) (fun _ => True) := by
  show SPres (Functor.mapConst PUnit.unit m) _
  rw [map_const]
  exact SPres.map' h

theorem matPairS_pres {sv : SV} : SPres (matPairS sv) (fun _ => True) := by
  unfold matPairS; repeat' spres

theorem matStOrgS_pres {rest : List SV} : SPres (matStOrgS rest) (fun _ => True) := by
  unfold matStOrgS
  repeat' first | spres_step | with_reducible exact matPairS_pres | split

theorem matOffsetsS_pres {lane esz : Nat} {rest : List SV} :
    SPres (matOffsetsS lane esz rest) (fun _ => True) := by
  unfold matOffsetsS
  repeat' first | spres_step | with_reducible exact matStOrgS_pres | split

theorem shiftOffS_pres {off : Arg} {d : Int} :
    SPres (shiftOffS off d) (fun _ => True) := by
  unfold shiftOffS
  repeat' first
    | spres_step
    | (with_reducible exact noOvf_pres (fun _ _ _ => SPres.sext') Symb.Op.noConfusion)
    | split

/-- Every successor thread produced by `step` keeps the thread's `lane`. -/
def SOut.LaneEq (l : Nat) : SOut → Prop
  | .next th | .load _ _ _ th | .store _ _ _ th | .pload _ _ _ th | .pstore _ _ _ th
  | .memset _ _ _ th | .memcpy _ _ _ th | .coll _ _ _ _ _ th | .matLoad _ _ _ _ _ th
  | .matStore _ _ _ _ _ th | .barrier _ _ th _ => th.lane = l
  | .branch _ t f => t.lane = l ∧ f.lane = l
  | .switch cs dflt => (∀ x ∈ cs, x.2.lane = l) ∧ dflt.lane = l
  | .done | .fault _ => True

private theorem fetch_pres {regs : Array SV} {o : Opnd} :
    SPres (fetchS regs o >>= defined) (fun _ => True) :=
  SPres.bindT fetchS_pres fun _ => defined_pres

private theorem exactOnly_pres {note : UInt8} :
    SPres (if (note == 0) = true then (pure () : SM Unit) else unsup "an approximate float operation")
      (fun _ => True) :=
  SPres.cond' SPres.pureT' SPres.unsup'

private theorem step_grows_ext {c : Code} {th : STh} {dst line : Nat} {note : UInt8}
    {name : String} {rty : Ty} {args : Array Opnd}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨.ext name rty args, dst, line, note⟩) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  unfold step; rw [hins]
  refine SPres.bindT exactOnly_pres fun _ => SPres.cond' SPres.unsup' (SPres.cond' ?_ ?_)
  · -- isMatStore
    cases args.toList with
    | nil => exact SPres.unsup'
    | cons vOp restOps =>
      refine SPres.bindT fetchS_pres fun vFrag => ?_
      cases vFrag with
      | vec es =>
        cases es with
        | nil => exact SPres.unsup'
        | cons e0 es1 =>
          cases es1 with
          | nil => exact SPres.unsup'
          | cons e1 _ =>
            refine SPres.bindT (discard_pres defined_pres) fun _ => SPres.bindT (discard_pres defined_pres) fun _ => ?_
            cases e0 with
            | flt k0 a0 =>
              cases e1 with
              | flt k1 a1 =>
                refine SPres.cond' (SPres.bindT (SPres.mapM' (fun _ => fetch_pres) _) fun restVs => ?_) SPres.bind_unsup'
                cases restVs with
                | nil => exact SPres.unsup'
                | cons h rest =>
                  cases h with
                  | ptr as al off =>
                    refine SPres.cond' ?_ SPres.bind_unsup'
                    cases c.L.info (.float k0) with
                    | error _ => exact SPres.unsup'
                    | ok ti =>
                      exact SPres.cond'
                        (SPres.bindT matOffsetsS_pres fun _ =>
                          SPres.bindT shiftOffS_pres fun _ =>
                          SPres.bindT shiftOffS_pres fun _ => SPres.pure' rfl)
                        SPres.bind_unsup'
                  | _ => exact SPres.unsup'
              | _ => exact SPres.unsup'
            | _ => exact SPres.unsup'
      | _ => exact SPres.unsup'
  · -- rest of .ext (after `let vs ← args.toList.mapM fetch`)
    refine SPres.bindT (SPres.mapM' (fun _ => fetch_pres) _) fun vs => ?_
    refine SPres.cond' ?_ (?_ )
    · -- isMatLoad
      cases rty with
      | vec n ety =>
        cases ety with
        | float k =>
          cases vs with
          | nil => exact SPres.unsup'
          | cons h rest =>
            cases h with
            | ptr as al off =>
              refine SPres.cond' ?_ SPres.bind_unsup'
              cases c.L.info (.float k) with
              | error _ => exact SPres.unsup'
              | ok ti =>
                exact SPres.cond'
                  (SPres.bindT matOffsetsS_pres fun _ =>
                    SPres.bindT shiftOffS_pres fun _ =>
                    SPres.bindT shiftOffS_pres fun _ => SPres.pure' rfl)
                  SPres.bind_unsup'
            | _ => exact SPres.unsup'
        | _ => exact SPres.unsup'
      | _ => exact SPres.unsup'
    · cases matInitOf name with
      | some isFilled =>
        refine SPres.cond' ?_ SPres.bind_unsup'
        cases isFilled with
        | true =>
          cases c.L.resolve rty with
          | vec n _ =>
            cases vs with
            | nil => exact SPres.unsup'
            | cons _ _ => exact SPres.pure' rfl
          | _ => exact SPres.unsup'
        | false =>
          cases c.L.resolve rty with
          | vec n e =>
            cases vs with
            | nil => exact SPres.unsup'
            | cons _ _ =>
              dsimp only
              cases c.L.resolve e with
              | float _ => exact SPres.pure' rfl
              | _ => exact SPres.unsup'
          | _ => exact SPres.unsup'
      | none =>
        refine SPres.cond' ?_ (SPres.cond' ?_ (SPres.cond' ?_ (SPres.cond' ?_ ?_)))
        · -- isLifetime
          split
          · refine SPres.cond' (SPres.pure' rfl) (SPres.cond' (SPres.cond' (SPres.pure' rfl) ?_) SPres.unsup')
            split
            · exact SPres.cond' (SPres.pure' rfl) SPres.bind_unsup'
            · exact SPres.unsup'
          · exact SPres.unsup'
        · -- isMemset
          split
          · refine SPres.cond' (SPres.cond_nested_unsup' ?_) SPres.bind_unsup'
            exact SPres.cond' (SPres.cond_nested_unsup' (SPres.pure' rfl)) (SPres.pure' rfl)
          · exact SPres.unsup'
        · -- isMemcpy
          split
          · refine SPres.cond' (SPres.cond_nested_unsup' (SPres.cond_nested_unsup' ?_)) SPres.bind_unsup'
            exact SPres.cond'
              (SPres.cond_nested_unsup' (SPres.cond_nested_unsup' (SPres.pure' rfl)))
              (SPres.cond_nested_unsup' (SPres.cond_nested_unsup' (SPres.pure' rfl)))
          · exact SPres.unsup'
        · -- isNop
          exact SPres.cond' (SPres.pure' rfl) SPres.bind_unsup'
        · -- extPure
          exact SPres.cond' (SPres.bindT extPure_pres fun _ => SPres.pure' rfl) SPres.bind_unsup'

private theorem step_grows_sync {c : Code} {th : STh} {dst line : Nat} {note : UInt8}
    {sk : Sync} {rty : Ty} {args : Array Opnd} {prio : Nat}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨.sync sk rty args prio, dst, line, note⟩) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  cases sk with
  | barrier isSimd =>
    cases isSimd with
    | true =>
      unfold step; rw [hins]
      exact SPres.bindT (discard_pres (SPres.mapM' (fun _ => fetch_pres) _)) fun _ => SPres.pure' rfl
    | false =>
      unfold step; rw [hins]
      exact SPres.bindT (SPres.mapM' (fun _ => fetch_pres) _) fun _ => SPres.pure' rfl
  | simd name consts =>
    unfold step; rw [hins]; dsimp only
    cases GroupEval.collOf name rty consts c.ftz with
    | error _ => exact SPres.unsup'
    | ok coll =>
      dsimp only
      cases coll.kind with
      | mma _ =>
        refine SPres.bindT (SPres.mapM' (fun _ => SPres.bindT fetchS_pres fun v => ?_) _) fun _ => SPres.pure' rfl
        cases v with
        | vec es =>
          cases es with
          | nil => exact SPres.unsup'
          | cons e0 rest =>
            cases rest with
            | nil => exact SPres.unsup'
            | cons e1 _ =>
              exact SPres.bindT (discard_pres defined_pres) fun _ =>
                SPres.bindT (discard_pres defined_pres) fun _ => SPres.pureT'
        | _ => exact SPres.unsup'
      | _ => exact SPres.bindT (SPres.mapM' (fun _ => fetch_pres) _) fun _ => SPres.pure' rfl
  | atomic _ | fence =>
    unfold step; rw [hins]
    exact SPres.unsup'

private theorem step_grows_extractelement {c : Code} {th : STh} {dst line : Nat} {note : UInt8}
    {v idx : Opnd} {pz : Val}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨.extractelement v idx pz, dst, line, note⟩) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  unfold step; rw [hins]
  refine SPres.bindT fetchS_pres fun sv => SPres.bindT fetch_pres fun si => ?_
  cases sv with
  | vec es =>
    cases si with
    | int w ia =>
      refine SPres.cond' ?_ SPres.bind_unsup'
      cases ia with
      | imm k =>
        exact SPres.cond' (SPres.pure' rfl) (SPres.bindT SPres.oblige' fun _ => SPres.pure' rfl)
      | _ =>
        refine SPres.bindT (discard_pres defined_pres) fun _ => ?_
        refine SPres.cond' (SPres.bindT (SPres.cmp' Symb.Op.noConfusion) fun _ => SPres.bindT SPres.oblige' fun _ => ?_) ?_
        all_goals
          exact SPres.bindT (SPres.foldlM' (fun _ _ => SPres.bindT SPres.eqN' fun _ => iteSV_pres _ _) _ _) fun _ =>
            SPres.pure' rfl
    | _ => exact SPres.unsup'
  | _ => exact SPres.unsup'

private theorem step_grows_insertelement {c : Code} {th : STh} {dst line : Nat} {note : UInt8}
    {v e idx : Opnd} {pz : Val}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨.insertelement v e idx pz, dst, line, note⟩) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  unfold step; rw [hins]
  refine SPres.bindT fetchS_pres fun sv => SPres.bindT fetchS_pres fun se => SPres.bindT fetch_pres fun si => ?_
  cases sv with
  | vec es =>
    cases si with
    | int w ia =>
      refine SPres.cond' SPres.unsup' (SPres.cond' ?_ SPres.bind_unsup')
      cases ia with
      | imm k =>
        exact SPres.cond' (SPres.pure' rfl) (SPres.bindT SPres.oblige' fun _ => SPres.pure' rfl)
      | _ =>
        refine SPres.bindT (discard_pres defined_pres) fun _ => SPres.bindT (discard_pres defined_pres) fun _ => ?_
        refine SPres.cond' (SPres.bindT (SPres.cmp' Symb.Op.noConfusion) fun _ => SPres.bindT SPres.oblige' fun _ => ?_) ?_
        all_goals
          exact SPres.bindT (SPres.mapM' (fun _ => SPres.cond' (SPres.bindT SPres.eqN' fun _ => iteSV_pres _ _) SPres.pureT') _)
            fun _ => SPres.pure' rfl
    | _ => exact SPres.unsup'
  | _ => exact SPres.unsup'

private theorem step_grows_switch {c : Code} {th : STh} {dst line : Nat} {note : UInt8}
    {cnd : Opnd} {dflt : Edge} {cases : Array (UInt64 × Edge)}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨.switch cnd dflt cases, dst, line, note⟩) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  unfold step; rw [hins]
  refine SPres.bindT fetch_pres fun sc => ?_
  cases sc with
  | int w x =>
    cases x with
    | imm b =>
      exact SPres.cond' (bind_jump fun _ _ => SPres.pure' rfl) SPres.bind_unsup'
    | _ =>
      refine SPres.cond' ?_ SPres.bind_unsup'
      refine SPres.bind_mapM_all (P := fun x : Arg × STh => x.2.lane = th.lane) (fun ⟨v, e⟩ => ?_) fun cs hcs => ?_
      · have htail : ∀ cond : Arg, SPres ((movesS th.regs e.moves >>= fun r =>
            pure { th with pc := e.pc, regs := r, steps := th.steps + 1 }) >>= fun t => pure (cond, t))
            (fun x : Arg × STh => x.2.lane = th.lane) :=
          fun _ => bind_jump fun _ _ => SPres.pure' rfl
        exact SPres.cond' (SPres.bindT SPres.eqN' htail) (SPres.bindT SPres.pureT' htail)
      · exact bind_jump fun _ _ => SPres.pure' ⟨fun x hx => hcs x (Array.mem_toList_iff.mpr hx), rfl⟩
  | _ => exact SPres.unsup'

private theorem step_grows_arith {c : Code} {th : STh} {op : POp} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨op, dst, line, note⟩)
    (hop : (match op with
      | .ibin .. | .icmp .. | .fbin .. | .fneg .. | .fcmp .. | .freeze .. | .cast .. => True
      | _ => False)) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  cases op with
  | ibin op fl _ a b =>
    unfold step; rw [hins]
    refine SPres.bindT fetch_pres fun sx => SPres.bindT checkIbinNote_pres fun _ => SPres.bindT fetch_pres fun sy => ?_
    cases sx with
    | vec _ =>
      cases sy with
      | vec _ => exact SPres.bindT (zipWithM2_pres (fun _ _ => ibinScalar_pres) _ _) fun _ => SPres.pure' rfl
      | _ => exact SPres.bindT ibinScalar_pres fun _ => SPres.pure' rfl
    | _ => exact SPres.bindT ibinScalar_pres fun _ => SPres.pure' rfl
  | icmp p _ a b =>
    unfold step; rw [hins]
    refine SPres.bindT fetch_pres fun sx => SPres.bindT fetch_pres fun sy => ?_
    cases sx with
    | vec _ =>
      cases sy with
      | vec _ => exact SPres.bindT (zipWithM2_pres (fun _ _ => icmpScalar_pres) _ _) fun _ => SPres.pure' rfl
      | _ => exact SPres.bindT icmpScalar_pres fun _ => SPres.pure' rfl
    | _ => exact SPres.bindT icmpScalar_pres fun _ => SPres.pure' rfl
  | fbin op _ k a b =>
    unfold step; rw [hins]
    refine SPres.bindT exactOnly_pres fun _ => ?_
    cases Concrete.fbinOf op with
    | none => exact SPres.unsup'
    | some f =>
      refine SPres.bindT fetch_pres fun sx => SPres.bindT fetch_pres fun sy => ?_
      cases sx with
      | vec _ =>
        cases sy with
        | vec _ => exact SPres.bindT (zipWithM2_pres (fun _ _ => fbinScalar_pres) _ _) fun _ => SPres.pure' rfl
        | _ => exact SPres.bindT fbinScalar_pres fun _ => SPres.pure' rfl
      | _ => exact SPres.bindT fbinScalar_pres fun _ => SPres.pure' rfl
  | fneg _ k a =>
    unfold step; rw [hins]
    refine SPres.bindT exactOnly_pres fun _ => SPres.bindT fetch_pres fun sx => ?_
    cases sx with
    | vec _ => exact SPres.bindT (SPres.mapM' (fun _ => fnegScalar_pres) _) fun _ => SPres.pure' rfl
    | _ => exact SPres.bindT fnegScalar_pres fun _ => SPres.pure' rfl
  | fcmp p _ k a b =>
    unfold step; rw [hins]
    refine SPres.bindT exactOnly_pres fun _ => SPres.bindT fetch_pres fun sx => SPres.bindT fetch_pres fun sy => ?_
    cases sx with
    | vec _ =>
      cases sy with
      | vec _ => exact SPres.bindT (zipWithM2_pres (fun _ _ => fcmpScalar_pres) _ _) fun _ => SPres.pure' rfl
      | _ => exact SPres.bindT fcmpScalar_pres fun _ => SPres.pure' rfl
    | _ => exact SPres.bindT fcmpScalar_pres fun _ => SPres.pure' rfl
  | freeze a =>
    unfold step; rw [hins]
    exact SPres.bindT fetch_pres fun _ => SPres.pure' rfl
  | cast op _ src dst a _ =>
    unfold step; rw [hins]
    exact SPres.bindT exactOnly_pres fun _ => SPres.bindT fetch_pres fun _ => castS_pres fun _ => rfl
  | _ => exact hop.elim

private theorem step_grows_mem {c : Code} {th : STh} {op : POp} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨op, dst, line, note⟩)
    (hop : (match op with
      | .gep .. | .load .. | .store .. | .alloca .. | .call .. => True
      | _ => False)) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  cases op with
  | gep src _ base idx _ =>
    unfold step; rw [hins]
    refine SPres.bindT fetch_pres fun sb => ?_
    cases sb with
    | ptr as al o =>
      exact SPres.cond'
        (SPres.bindT (SPres.mapM' (fun _ => fetch_pres) _) fun _ =>
          SPres.bindT gepOff_pres fun _ =>
          SPres.bindT (SPres.bin' Symb.Op.noConfusion) fun _ =>
          SPres.bindT (noOvf_pres (fun _ _ _ => SPres.sext') Symb.Op.noConfusion) fun _ =>
          SPres.bindT SPres.oblige' fun _ => SPres.pure' rfl)
        SPres.bind_unsup'
    | _ => exact SPres.unsup'
  | load ty a _ =>
    unfold step; rw [hins]
    refine SPres.bindT fetch_pres fun sa => ?_
    cases sa with
    | ptr as al o =>
      exact SPres.cond' SPres.unsup'
        (SPres.cond' (SPres.cond' (SPres.pure' rfl) SPres.bind_unsup') (SPres.pure' rfl))
    | _ => exact SPres.unsup'
  | store ty v a _ =>
    unfold step; rw [hins]
    refine SPres.bindT fetch_pres fun _ => SPres.bindT fetch_pres fun sa => ?_
    cases sa with
    | ptr as al o =>
      exact SPres.cond' SPres.unsup'
        (SPres.cond' (SPres.cond' (SPres.pure' rfl) SPres.bind_unsup') (SPres.pure' rfl))
    | _ => exact SPres.unsup'
  | alloca ty cnt _ =>
    unfold step; rw [hins]; dsimp only
    cases cnt with
    | none =>
      refine SPres.bindT SPres.pureT' fun _ => ?_
      cases c.L.info ty with
      | error _ => exact SPres.unsup'
      | ok _ => exact SPres.cond' (SPres.pure' rfl) SPres.bind_unsup'
    | some o =>
      refine SPres.bindT fetch_pres fun sc => ?_
      cases sc with
      | int w a =>
        cases a with
        | imm k =>
          refine SPres.cond' (SPres.bindT SPres.pureT' fun _ => ?_) SPres.bind_unsup'
          cases c.L.info ty with
          | error _ => exact SPres.unsup'
          | ok _ => exact SPres.cond' (SPres.pure' rfl) SPres.bind_unsup'
        | _ => exact SPres.bind_unsup'
      | _ => exact SPres.bind_unsup'
  | call g args =>
    unfold step; rw [hins]
    exact SPres.cond' (SPres.bindT (SPres.mapM' (fun _ => fetchS_pres) _) fun _ => SPres.pure' rfl) SPres.bind_unsup'
  | _ => exact hop.elim

private theorem step_grows_vec {c : Code} {th : STh} {op : POp} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨op, dst, line, note⟩)
    (hop : (match op with
      | .select .. | .shufflevector .. | .extractvalue .. | .insertvalue .. => True
      | _ => False)) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  cases op with
  | select cnd a b _ =>
    unfold step; rw [hins]
    refine SPres.bindT fetch_pres fun sc => ?_
    cases sc with
    | int w x =>
      cases w with
      | zero => exact SPres.unsup'
      | succ w =>
        cases w with
        | zero =>
          exact SPres.bindT fetchS_pres fun _ => SPres.bindT fetchS_pres fun _ =>
            SPres.bindT (iteSV_pres _ _) fun _ => SPres.pure' rfl
        | succ _ => exact SPres.unsup'
    | vec cs =>
      refine SPres.bindT fetchS_pres fun av => SPres.bindT fetchS_pres fun bv => ?_
      cases av with
      | vec xs =>
        cases bv with
        | vec ys =>
          exact SPres.bindT (zipWithM3_pres (fun c1 _ _ => by
            cases c1 with
            | int w cb =>
              cases w with
              | zero => exact SPres.unsup'
              | succ w =>
                cases w with
                | zero => exact iteSV_pres _ _
                | succ _ => exact SPres.unsup'
            | _ => exact SPres.unsup') _ _ _) fun _ => SPres.pure' rfl
        | _ => exact SPres.unsup'
      | _ => exact SPres.unsup'
    | _ => exact SPres.unsup'
  | shufflevector a b sh _ =>
    unfold step; rw [hins]
    refine SPres.bindT fetchS_pres fun sa => SPres.bindT fetchS_pres fun sb => ?_
    cases sa with
    | vec _ =>
      cases sb with
      | vec _ => exact SPres.bindT shuffleSV_pres fun _ => SPres.pure' rfl
      | _ => exact SPres.unsup'
    | _ => exact SPres.unsup'
  | extractvalue a idx =>
    unfold step; rw [hins]
    exact SPres.bindT fetchS_pres fun _ => SPres.bindT (extractSV_pres _ _) fun _ => SPres.pure' rfl
  | insertvalue a e idx =>
    unfold step; rw [hins]
    exact SPres.bindT fetchS_pres fun _ => SPres.bindT fetchS_pres fun _ =>
      SPres.cond' SPres.unsup' (SPres.bindT (insertSV_pres _ _ _) fun _ => SPres.pure' rfl)
  | _ => exact hop.elim

private theorem step_grows_ctrl {c : Code} {th : STh} {op : POp} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨op, dst, line, note⟩)
    (hop : (match op with
      | .br .. | .condbr .. | .ret .. | .fault .. | .atomicrmw .. | .cmpxchg .. | .fence .. => True
      | _ => False)) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  cases op with
  | br e =>
    unfold step; rw [hins]
    exact bind_jump fun _ _ => SPres.pure' rfl
  | condbr cnd te fe =>
    unfold step; rw [hins]
    refine SPres.bindT fetch_pres fun sc => ?_
    cases sc with
    | int w x =>
      cases w with
      | zero => exact SPres.unsup'
      | succ w =>
        cases w with
        | zero =>
          cases x with
          | imm b => exact bind_jump fun _ _ => SPres.pure' rfl
          | _ => exact bind_jump fun _ _ => bind_jump fun _ _ => SPres.pure' ⟨rfl, rfl⟩
        | succ _ => exact SPres.unsup'
    | _ => exact SPres.unsup'
  | ret v =>
    unfold step; rw [hins]
    refine SPres.bindT (option_mapM_pres (fun _ => fetch_pres) _) fun _ => ?_
    cases th.stack with
    | nil => exact SPres.pure' trivial
    | cons _ _ => exact SPres.pure' rfl
  | fault f =>
    unfold step; rw [hins]
    cases f <;> first | exact SPres.unsup' | exact SPres.pure' trivial
  | atomicrmw | cmpxchg | fence =>
    unfold step; rw [hins]; exact SPres.unsup'
  | _ => exact hop.elim

/-- **A step extends the DAG**, preserves obligations, and keeps `lane`. -/
theorem step_grows {c : Code} {th : STh} : SPres (step c th) (SOut.LaneEq th.lane) := by
  rcases hins : (c.fns.getD th.fn default).code.getD th.pc default with ⟨op, dst, line, note⟩
  cases op with
  | ext => exact step_grows_ext hins
  | sync => exact step_grows_sync hins
  | extractelement => exact step_grows_extractelement hins
  | insertelement => exact step_grows_insertelement hins
  | switch => exact step_grows_switch hins
  | ibin | icmp | fbin | fneg | fcmp | freeze | cast => exact step_grows_arith hins trivial
  | gep | load | store | alloca | call => exact step_grows_mem hins trivial
  | select | shufflevector | extractvalue | insertvalue => exact step_grows_vec hins trivial
  | br | condbr | ret | fault | atomicrmw | cmpxchg | fence => exact step_grows_ctrl hins trivial

end AIRLean.Prove
