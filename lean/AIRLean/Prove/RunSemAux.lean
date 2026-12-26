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
  obtain ⟨rfl, rfl⟩ := e; exact ⟨Dag.Sub.refl _, fun _ h => h, h⟩

theorem bind' {α β : Type} {m : SM α} {f : α → SM β} {Q1 : α → Prop} {Q : β → Prop}
    (h1 : SPres m Q1) (h2 : ∀ a, Q1 a → SPres (f a) Q) : SPres (m >>= f) Q := by
  intro ss b ss' e
  simp only [StateT.run, bind, StateT.bind, Except.bind] at e
  split at e
  · cases e
  · rename_i r hr
    obtain ⟨h1s, h1o, h1q⟩ := h1 ss r.1 r.2 hr
    obtain ⟨h2s, h2o, h2q⟩ := h2 r.1 h1q r.2 b ss' e
    exact ⟨h1s.trans h2s, fun x hx => h2o x (h1o x hx), h2q⟩

theorem bindT {α β : Type} {m : SM α} {f : α → SM β} {Q : β → Prop}
    (h1 : SPres m (fun _ => True)) (h2 : ∀ a, SPres (f a) Q) : SPres (m >>= f) Q :=
  bind' h1 fun a _ => h2 a

theorem throw' {α : Type} {Q : α → Prop} {e : String} : SPres (throw e : SM α) Q := by
  intro ss b ss' h; simp only [StateT.run, throw, throwThe, MonadExceptOf.throw] at h; cases h

private theorem bind_throw' {α β : Type} {e : String} {f : α → SM β} {Q : β → Prop} :
    SPres ((throw e : SM α) >>= f) Q :=
  bind' (Q1 := fun _ => False) throw' fun _ h => h.elim

theorem liftD' {f : Dag → Dag × Arg} (hf : ∀ d d' r, f d = (d', r) → d.Sub d') :
    SPres (liftD f) (fun _ => True) := by
  intro ss a ss' e
  simp only [liftD, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e; exact ⟨hf _ _ _ rfl, fun _ h => h, trivial⟩

theorem oblige' {a : Arg} {why : String} : SPres (oblige a why) (fun _ => True) := by
  intro ss b ss' e; unfold oblige at e; split at e
  · exact (pure' (Q := fun _ => True) trivial) ss b ss' e
  · simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact ⟨Dag.Sub.refl _, fun x hx => Array.mem_push_of_mem _ hx, trivial⟩

theorem map' {α β : Type} {m : SM α} {f : α → β} {Q : β → Prop}
    (h : SPres m (fun a => Q (f a))) : SPres (f <$> m) Q := by
  rw [map_eq_pure_bind]; exact bind' h fun _ ha => pure' ha

theorem unsup' {α : Type} {Q : α → Prop} {e : String} : SPres (unsup e : SM α) Q := throw'
private theorem bind_unsup' {α β : Type} {e : String} {f : α → SM β} {Q : β → Prop} :
    SPres ((unsup e : SM α) >>= f) Q := bind_throw'

theorem mapM_all {α β : Type} {f : α → SM β} {P : β → Prop} (hf : ∀ a, SPres (f a) P) :
    ∀ l : List α, SPres (l.mapM f) (fun bs => ∀ b ∈ bs, P b)
  | [] => pure' (by simp)
  | a :: l => by
    simp only [List.mapM_cons]
    exact bind' (hf a) fun b hb => bind' (mapM_all hf l) fun bs hbs =>
      pure' fun x hx => (List.mem_cons.mp hx).elim (· ▸ hb) (hbs x)

theorem mapM' {α β : Type} {f : α → SM β} (hf : ∀ a, SPres (f a) (fun _ => True)) :
    ∀ l : List α, SPres (l.mapM f) (fun _ => True) := fun l ss a ss' e =>
  let ⟨s, o, _⟩ := mapM_all hf l ss a ss' e; ⟨s, o, trivial⟩

theorem bind_mapM_all {α β γ : Type} {f : α → SM β} {l : List α} {P : β → Prop}
    {g : List β → SM γ} {Q : γ → Prop}
    (hf : ∀ a, SPres (f a) P) (hg : ∀ bs, (∀ b ∈ bs, P b) → SPres (g bs) Q) :
    SPres (l.mapM f >>= g) Q := bind' (mapM_all hf l) hg

theorem foldlM' {α β : Type} {f : β → α → SM β} (hf : ∀ b a, SPres (f b a) (fun _ => True)) :
    ∀ (l : List α) (b : β), SPres (l.foldlM f b) (fun _ => True)
  | [], _ => pure' trivial
  | a :: l, b => by simp only [List.foldlM_cons]; exact bindT (hf b a) fun b' => foldlM' hf l b'

theorem bin' {op : Symb.Op} {w : Nat} {a b : Arg} (h : op ≠ .var) :
    SPres (bin op w a b) (fun _ => True) := liftD' fun _ _ _ e => (bin_val h e).1
theorem cmp' {op : Symb.Op} {w : Nat} {a b : Arg} (h : op ≠ .var) :
    SPres (cmp op w a b) (fun _ => True) := liftD' fun _ _ _ e => (cmp_val h e).1
theorem not1' {a : Arg} : SPres (not1 a) (fun _ => True) := liftD' fun _ _ _ e => (not1_val e).1
theorem and1' {a b : Arg} : SPres (and1 a b) (fun _ => True) := liftD' fun _ _ _ e => (and1_val e).1
theorem eqN' {w : Nat} {a b : Arg} : SPres (eqN w a b) (fun _ => True) := liftD' fun _ _ _ e => (eq_val e).1
theorem zext' {aw w : Nat} {a : Arg} : SPres (zext aw w a) (fun _ => True) := liftD' fun _ _ _ e => (zext_val e).1
theorem sext' {aw w : Nat} {a : Arg} : SPres (sext aw w a) (fun _ => True) := liftD' fun _ _ _ e => (sext_val e).1
theorem extract' {aw lo w : Nat} {a : Arg} : SPres (extract aw lo w a) (fun _ => True) := liftD' fun _ _ _ e => (extract_val e).1
theorem ite' {w : Nat} {c a b : Arg} : SPres (ite w c a b) (fun _ => True) := liftD' fun _ _ _ e => (ite_val e).1
theorem opq' {o : Opq} {a b c : Arg} : SPres (opq o a b c) (fun _ => True) := liftD' fun _ _ _ e => (FloatBV.opq_val e).1
theorem cond' {c : Prop} [Decidable c] {α : Type} {a b : SM α} {Q : α → Prop}
    (ha : SPres a Q) (hb : SPres b Q) : SPres (if c then a else b) Q := by by_cases h : c <;> simp [h, ha, hb]
private theorem dcond' {c : Prop} [Decidable c] {α : Type} {a : c → SM α} {b : ¬c → SM α} {Q : α → Prop}
    (ha : ∀ h, SPres (a h) Q) (hb : ∀ h, SPres (b h) Q) : SPres (dite c a b) Q := by by_cases h : c <;> simp [h, ha, hb]
private theorem pureT' {α : Type} {a : α} : SPres (pure a) (fun _ => True) := pure' trivial
private theorem ne_var_ite' {c : Prop} [Decidable c] {a b : Symb.Op} (ha : a ≠ .var) (hb : b ≠ .var) :
    (if c then a else b) ≠ .var := by split <;> assumption

end SPres

local macro "spres_ne_var" : tactic => `(tactic| first
  | exact Symb.Op.noConfusion
  | (refine SPres.ne_var_ite' ?_ ?_ <;> exact Symb.Op.noConfusion)
  | ((repeat' split) <;> exact Symb.Op.noConfusion))

/-- Core monadic combinators for `SPres` (used where no primitive DAG leaf ops appear). -/
local macro "spres_comb" : tactic => `(tactic| first
  | with_reducible exact SPres.bind_unsup'
  | with_reducible exact SPres.bind_throw'
  | with_reducible refine SPres.bindT ?_ fun _ => ?_
  | with_reducible refine SPres.cond' ?_ ?_
  | with_reducible exact SPres.unsup'
  | with_reducible exact SPres.throw'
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
  cases op <;> (unfold intBin; dsimp only; repeat' first
    | spres_step
    | ((with_reducible refine noOvf_pres (fun _ _ _ => SPres.sext') ?_); spres_ne_var)
    | ((with_reducible refine noOvf_pres (fun _ _ _ => SPres.zext') ?_); spres_ne_var)
    | split)

theorem icmpN_pres {p : ICmp} {w : Nat} {x y : Arg} : SPres (icmpN p w x y) (fun _ => True) := by
  cases p <;> unfold icmpN <;> repeat' spres_step

theorem fetchS_pres {regs : Array SV} {o : Opnd} : SPres (fetchS regs o) (fun _ => True) := by
  cases o with | reg _ => exact SPres.pure' trivial | const v => unfold fetchS; repeat' spres

theorem defined_pres {v : SV} : SPres (defined v) (fun _ => True) :=
  SPres.cond' SPres.unsup' (SPres.pure' trivial)

theorem foldl_set_size (vs : List (Nat × SV)) : ∀ regs : Array SV,
    (vs.foldl (fun r dv => r.setIfInBounds dv.1 dv.2) regs).size = regs.size := by
  induction vs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [List.foldl_cons]; rw [ih]; simp

theorem movesS_pres {regs : Array SV} {ms : List (Nat × Opnd)} :
    SPres (movesS regs ms) (fun r => r.size = regs.size) := by
  unfold movesS
  exact SPres.bindT (SPres.mapM' (fun _ => by repeat' first | exact fetchS_pres | spres) _)
    fun _ => SPres.pure' (foldl_set_size _ _)

theorem bind_jump {β : Type} {regs : Array SV} {ms : List (Nat × Opnd)} {mk : Array SV → STh}
    {h : STh → SM β} {Q : β → Prop} (hh : ∀ r : Array SV, r.size = regs.size → SPres (h (mk r)) Q) :
    SPres ((movesS regs ms >>= fun r => pure (mk r)) >>= h) Q :=
  SPres.bind' (Q1 := fun t => ∃ r : Array SV, r.size = regs.size ∧ t = mk r)
    (SPres.bind' movesS_pres fun r hr => SPres.pure' ⟨r, hr, rfl⟩) fun _ ⟨r, hr, e⟩ => e ▸ hh r hr

theorem gepRest_pres {L : Layout} : ∀ {t : Ty} {is : List SV}, SPres (gepRest L t is) (fun _ => True)
  | _, [] => by unfold gepRest; spres
  | _, .int _ _ :: _ => by unfold gepRest; repeat' first | exact gepRest_pres | spres
  | _, .flt _ _ :: _ | _, .ptr _ _ _ :: _ | _, .vec _ :: _ | _, .agg _ :: _ | _, .unset :: _ => by
    unfold gepRest; spres

theorem gepOff_pres {L : Layout} {t : Ty} {is : List SV} : SPres (gepOff L t is) (fun _ => True) := by
  unfold gepOff; repeat' first | exact gepRest_pres | spres

theorem clampToWidth_pres {vw w2 : Nat} {ds : Bool} {v : Arg} :
    SPres (clampToWidth vw w2 ds v) (fun _ => True) := by
  unfold clampToWidth; repeat' spres

mutual
theorem iteSV_pres {c : Arg} : ∀ (x y : SV), SPres (iteSV c x y) (fun _ => True)
  | .int _ _, .int _ _ | .flt _ _, .flt _ _ | .ptr _ _ _, .ptr _ _ _ => by unfold iteSV; repeat' spres
  | .vec xs, .vec ys | .agg xs, .agg ys => by
    unfold iteSV; dsimp only; repeat' first | exact iteSVList_pres xs ys | spres
  | .int _ _, .flt _ _ | .int _ _, .ptr _ _ _ | .int _ _, .vec _ | .int _ _, .agg _ | .int _ _, .unset
  | .flt _ _, .int _ _ | .flt _ _, .ptr _ _ _ | .flt _ _, .vec _ | .flt _ _, .agg _ | .flt _ _, .unset
  | .ptr _ _ _, .int _ _ | .ptr _ _ _, .flt _ _ | .ptr _ _ _, .vec _ | .ptr _ _ _, .agg _ | .ptr _ _ _, .unset
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .agg _, .int _ _ | .agg _, .flt _ _ | .agg _, .ptr _ _ _ | .agg _, .vec _ | .agg _, .unset
  | .unset, _ => by unfold iteSV; spres

theorem iteSVList_pres {c : Arg} : ∀ (xs ys : List SV), SPres (iteSV.iteSVList c xs ys) (fun _ => True)
  | [], [] => SPres.pure' trivial
  | x :: xs, y :: ys => SPres.bindT (iteSV_pres x y) fun _ => SPres.bindT (iteSVList_pres xs ys) fun _ => SPres.pure' trivial
  | [], _ :: _ | _ :: _, [] => SPres.unsup'
end

theorem zipWithM2_pres {α β γ : Type} {f : α → β → SM γ} (hf : ∀ a b, SPres (f a b) (fun _ => True)) :
    ∀ xs ys, SPres (zipWithM2 f xs ys) (fun _ => True)
  | [], [] => SPres.pure' trivial
  | x :: xs, y :: ys => SPres.bindT (hf x y) fun _ => SPres.bindT (zipWithM2_pres hf xs ys) fun _ => SPres.pure' trivial
  | [], _ :: _ | _ :: _, [] => SPres.unsup'

theorem zipWithM3_pres {α β γ δ : Type} {f : α → β → γ → SM δ} (hf : ∀ a b c, SPres (f a b c) (fun _ => True)) :
    ∀ xs ys zs, SPres (zipWithM3 f xs ys zs) (fun _ => True)
  | [], [], [] => SPres.pure' trivial
  | x :: xs, y :: ys, z :: zs =>
    SPres.bindT (hf x y z) fun _ => SPres.bindT (zipWithM3_pres hf xs ys zs) fun _ => SPres.pure' trivial
  | [], [], _ :: _ | [], _ :: _, [] | [], _ :: _, _ :: _
  | _ :: _, [], [] | _ :: _, [], _ :: _ | _ :: _, _ :: _, [] => SPres.unsup'

theorem extractSV_pres : ∀ (v : SV) (idx : List Nat), SPres (extractSV v idx) (fun _ => True)
  | _, [] => SPres.pure' trivial
  | .agg fs, i :: is => by unfold extractSV; cases fs[i]? with | none => exact SPres.unsup' | some f => exact extractSV_pres f is
  | .int _ _, _ :: _ | .flt _ _, _ :: _ | .ptr _ _ _, _ :: _ | .vec _, _ :: _ | .unset, _ :: _ => SPres.unsup'

theorem insertSV_pres : ∀ (v : SV) (idx : List Nat) (e : SV), SPres (insertSV v idx e) (fun _ => True)
  | _, [], _ => SPres.pure' trivial
  | .agg _, _ :: is, e => by
    unfold insertSV; split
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
  unfold bytesOfSM; refine SPres.mapM' (fun _ => by repeat' spres_step) _

theorem concatBytesSM_pres : ∀ (bs : List Arg), SPres (concatBytesSM bs) (fun _ => True)
  | [] | [_] => SPres.pure' trivial
  | _ :: b :: rest => SPres.bindT (concatBytesSM_pres (b :: rest)) fun _ => SPres.liftD' fun _ _ _ e => (concat_val e).1

theorem encodeFlatSM_pres {L : Layout} {ty : Ty} {x : SV} : SPres (encodeFlatSM L ty x) (fun _ => True) := by
  unfold encodeFlatSM
  repeat' first | spres_step | with_reducible exact bytesOfSM_pres | (with_reducible refine SPres.mapM' (fun _ => ?_) _) | split

theorem decodeFlatSM_pres {L : Layout} {ty : Ty} {bs : List Arg} : SPres (decodeFlatSM L ty bs) (fun _ => True) := by
  unfold decodeFlatSM
  repeat' first | spres_step | with_reducible exact concatBytesSM_pres _ | (with_reducible refine SPres.mapM' (fun _ => ?_) _) | split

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
  unfold extConvertVal; repeat' first | spres_step | with_reducible exact clampToWidth_pres | split

theorem extTailVal_pres {c : Code} {rty : Ty} {name : String} {vs : List SV} :
    SPres (extTailVal c rty name vs) (fun _ => True) := by
  unfold extTailVal; repeat' first | spres_step | split

theorem extMoreVal_pres {c : Code} {rty : Ty} {name : String} {vs : List SV} :
    SPres (extMoreVal c rty name vs) (fun _ => True) := by
  unfold extMoreVal
  repeat' first | spres_step | with_reducible exact clampToWidth_pres | with_reducible exact extTailVal_pres | split

theorem extPureScalar_pres {c : Code} {rty : Ty} {name : String} {vs : List SV} :
    SPres (extPureScalar c rty name vs) (fun _ => True) := by
  unfold extPureScalar
  repeat' first | spres_step | with_reducible exact extConvertVal_pres | with_reducible exact extMoreVal_pres | split

theorem extPure_pres {c : Code} {rty : Ty} {name : String} {vs : List SV} :
    SPres (extPure c rty name vs) (fun _ => True) := by
  unfold extPure
  repeat' first
    | spres_step
    | with_reducible exact extPureScalar_pres
    | (with_reducible refine SPres.mapM' (fun _ => extPureScalar_pres) _)
    | split

theorem ptrAddr_pres {al : Nat} {off : Arg} : SPres (ptrAddr al off) (fun _ => True) := by
  unfold ptrAddr; repeat' spres

theorem udivSafeLane_pres {op : BinOp} {sv : SV} : SPres (udivSafeLane op sv) (fun _ => True) := by
  unfold udivSafeLane; repeat' spres

theorem udivSafeLanes_pres {op : BinOp} : ∀ (xs : List SV), SPres (udivSafeLanes op xs) (fun _ => True)
  | [] => SPres.pure' trivial
  | _ :: xs => SPres.bindT udivSafeLane_pres fun _ => udivSafeLanes_pres xs

theorem checkIbinNote_pres {note : UInt8} {op : BinOp} {sx : SV} : SPres (checkIbinNote note op sx) (fun _ => True) := by
  unfold checkIbinNote
  repeat' first | spres_step | with_reducible exact udivSafeLanes_pres _ | with_reducible exact udivSafeLane_pres | split

theorem ibinScalar_pres {op : BinOp} {fl : Flags} {x y : SV} : SPres (ibinScalar op fl x y) (fun _ => True) := by
  unfold ibinScalar; repeat' first | spres_step | with_reducible exact intBin_pres | split

theorem icmpScalar_pres {p : ICmp} {x y : SV} : SPres (icmpScalar p x y) (fun _ => True) := by
  unfold icmpScalar
  repeat' first | spres_step | with_reducible exact icmpN_pres | with_reducible exact ptrAddr_pres | split

theorem fbinScalar_pres {c : Code} {f : Float.FBin} {k : FKind} {x y : SV} :
    SPres (fbinScalar c f k x y) (fun _ => True) := by unfold fbinScalar; repeat' spres

theorem fnegScalar_pres {k : FKind} {x : SV} : SPres (fnegScalar k x) (fun _ => True) := by
  unfold fnegScalar; repeat' spres

theorem fcmpScalar_pres {c : Code} {p : FCmp} {k : FKind} {x y : SV} :
    SPres (fcmpScalar c p k x y) (fun _ => True) := by unfold fcmpScalar; repeat' spres

theorem option_mapM_pres {α β : Type} {f : α → SM β} (hf : ∀ a, SPres (f a) (fun _ => True)) :
    ∀ o : Option α, SPres (o.mapM f) (fun _ => True)
  | none => SPres.pure' trivial
  | some a => SPres.bindT (hf a) fun _ => SPres.pure' trivial

theorem discard_pres {α : Type} {m : SM α} (h : SPres m (fun _ => True)) : SPres (discard m) (fun _ => True) := by
  show SPres (Functor.mapConst PUnit.unit m) _; rw [map_const]; exact SPres.map' h

theorem matPairS_pres {sv : SV} : SPres (matPairS sv) (fun _ => True) := by unfold matPairS; repeat' spres
theorem matStOrgS_pres {rest : List SV} : SPres (matStOrgS rest) (fun _ => True) := by
  unfold matStOrgS; repeat' first | spres_step | with_reducible exact matPairS_pres | split
theorem matOffsetsS_pres {lane esz : Nat} {rest : List SV} : SPres (matOffsetsS lane esz rest) (fun _ => True) := by
  unfold matOffsetsS; repeat' first | spres_step | with_reducible exact matStOrgS_pres | split
theorem shiftOffS_pres {off : Arg} {d : Int} : SPres (shiftOffS off d) (fun _ => True) := by
  unfold shiftOffS
  repeat' first | spres_step | (with_reducible exact noOvf_pres (fun _ _ _ => SPres.sext') Symb.Op.noConfusion) | split

/-- Every successor thread produced by `step` keeps the thread's `lane`. -/
def SOut.LaneEq (l : Nat) : SOut → Prop
  | .next th | .load _ _ _ th | .store _ _ _ th | .pload _ _ _ th | .pstore _ _ _ th
  | .memset _ _ _ th | .memcpy _ _ _ th | .coll _ _ _ _ _ th | .matLoad _ _ _ _ _ th
  | .matStore _ _ _ _ _ th | .barrier _ _ th _ => th.lane = l
  | .branch _ t f => t.lane = l ∧ f.lane = l
  | .switch cs dflt => (∀ x ∈ cs, x.2.lane = l) ∧ dflt.lane = l
  | .done | .fault _ => True

private theorem fetch_pres {regs : Array SV} {o : Opnd} : SPres (fetchS regs o >>= defined) (fun _ => True) :=
  SPres.bindT fetchS_pres fun _ => defined_pres

local macro "spres_lane" : tactic => `(tactic| repeat' first
  | ((with_reducible refine SPres.pure' ?_); first | exact rfl | exact trivial | exact ⟨rfl, rfl⟩)
  | (with_reducible refine bind_jump fun _ _ => ?_)
  | exact castS_pres (fun _ => rfl)
  | spres_step
  | with_reducible refine SPres.dcond' (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact fetch_pres
  | with_reducible exact fetchS_pres
  | with_reducible exact defined_pres
  | with_reducible exact checkIbinNote_pres
  | with_reducible exact ibinScalar_pres
  | with_reducible exact icmpScalar_pres
  | with_reducible exact fbinScalar_pres
  | with_reducible exact fnegScalar_pres
  | with_reducible exact fcmpScalar_pres
  | with_reducible exact gepOff_pres
  | with_reducible exact shuffleSV_pres
  | with_reducible exact extPure_pres
  | with_reducible exact matOffsetsS_pres
  | with_reducible exact shiftOffS_pres
  | with_reducible exact extractSV_pres _ _
  | with_reducible exact insertSV_pres _ _ _
  | with_reducible exact iteSV_pres _ _
  | (with_reducible exact noOvf_pres (fun _ _ _ => SPres.sext') Symb.Op.noConfusion)
  | (with_reducible refine discard_pres ?_)
  | (with_reducible refine option_mapM_pres (fun _ => ?_) _)
  | (with_reducible refine zipWithM2_pres (fun _ _ => ?_) _ _)
  | (with_reducible refine zipWithM3_pres (fun _ _ _ => ?_) _ _ _)
  | (with_reducible refine SPres.mapM' (fun _ => ?_) _)
  | (with_reducible refine SPres.foldlM' (fun _ _ => ?_) _ _)
  | with_reducible apply SPres.map'
  | split)

private theorem step_grows_switch {c : Code} {th : STh} {dst line : Nat} {note : UInt8}
    {cnd : Opnd} {dflt : Edge} {cases : Array (UInt64 × Edge)}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨.switch cnd dflt cases, dst, line, note⟩) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  unfold step; rw [hins]
  refine SPres.bindT fetch_pres fun sc => ?_
  cases sc with
  | int w x =>
    cases x with
    | imm _ => exact SPres.cond' (bind_jump fun _ _ => SPres.pure' rfl) SPres.bind_unsup'
    | _ =>
      refine SPres.cond' (SPres.bind_mapM_all (P := fun x : Arg × STh => x.2.lane = th.lane)
        (fun ⟨_, e⟩ => by
          have htail : ∀ cond : Arg, SPres ((movesS th.regs e.moves >>= fun r =>
              pure { th with pc := e.pc, regs := r, steps := th.steps + 1 }) >>= fun t => pure (cond, t))
              (fun x : Arg × STh => x.2.lane = th.lane) := fun _ =>
            bind_jump fun _ _ => SPres.pure' rfl
          exact SPres.cond' (SPres.bindT SPres.eqN' htail) (SPres.bindT SPres.pureT' htail))
        fun _ hcs => bind_jump fun _ _ => SPres.pure' ⟨fun x hx => hcs x (Array.mem_toList_iff.mpr hx), rfl⟩)
        SPres.bind_unsup'
  | _ => exact SPres.unsup'

private theorem step_grows_ext {c : Code} {th : STh} {dst line : Nat} {note : UInt8}
    {name : String} {rty : Ty} {args : Array Opnd}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨.ext name rty args, dst, line, note⟩) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  unfold step; rw [hins]; dsimp only; spres_lane

private theorem step_grows_sync {c : Code} {th : STh} {dst line : Nat} {note : UInt8}
    {k : Sync} {rty : Ty} {args : Array Opnd} {prio : Nat}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨.sync k rty args prio, dst, line, note⟩) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  rcases k with ⟨_ | _⟩ | ⟨_, _⟩ <;> (unfold step; rw [hins]; dsimp only; spres_lane)

private theorem step_grows_vec {c : Code} {th : STh} {dst line : Nat} {note : UInt8} {op : POp}
    (hins : (c.fns.getD th.fn default).code.getD th.pc default = ⟨op, dst, line, note⟩)
    (hop : (∃ v i pz, op = .extractelement v i pz) ∨ (∃ v e i pz, op = .insertelement v e i pz) ∨
      (∃ cnd a b pz, op = .select cnd a b pz) ∨ (∃ g args, op = .call g args)) :
    SPres (step c th) (SOut.LaneEq th.lane) := by
  rcases hop with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    (unfold step; rw [hins]; dsimp only; spres_lane)

/-- **A step extends the DAG**, preserves obligations, and keeps `lane`. -/
theorem step_grows {c : Code} {th : STh} : SPres (step c th) (SOut.LaneEq th.lane) := by
  rcases hins : (c.fns.getD th.fn default).code.getD th.pc default with ⟨op, dst, line, note⟩
  cases op with
  | switch => exact step_grows_switch hins
  | ext => exact step_grows_ext hins
  | sync => exact step_grows_sync hins
  | extractelement => exact step_grows_vec hins (.inl ⟨_, _, _, rfl⟩)
  | insertelement => exact step_grows_vec hins (.inr (.inl ⟨_, _, _, _, rfl⟩))
  | select => exact step_grows_vec hins (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | call => exact step_grows_vec hins (.inr (.inr (.inr ⟨_, _, rfl⟩)))
  | ibin | icmp | fbin | fneg | fcmp | freeze | cast
  | gep | load | store | alloca
  | shufflevector | extractvalue | insertvalue
  | br | condbr | ret | fault | atomicrmw | cmpxchg | fence =>
    unfold step; rw [hins]; dsimp only; spres_lane

end AIRLean.Prove
