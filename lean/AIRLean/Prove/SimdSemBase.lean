import AIRLean.Prove.Simd
import AIRLean.Prove.ExecSem
import AIRLean.Prove.RunSemVal
import AIRLean.Prove.ProofUtil

/-!
# Soundness of symbolic SIMD-group collectives (`Simd.lean`)

Shared relations, `SM` run lemmas, concrete collective lane helpers, and parametric
`foldlM`/`forIn` simulation combinators used across `SimdSemMma`, `SimdSemReduce`, and `SimdSem`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Group

/-! ## Shared predicates and concrete collective helpers -/

/-- Lane-wise relation between optional symbolic and concrete values. -/
def OptSVOK (V : Nat → PBV) : Option SV → Option Val → Prop
  | none, none => True
  | some s, some v => SVOK V s v
  | _, _ => False

/-- Lane-by-lane correspondence between symbolic and concrete collective operand tables. -/
def ActOK (V : Nat → PBV) (act : Array (Option (Array SV))) (actC : Array (Option (Array Val))) : Prop :=
  act.size = SIMD ∧ actC.size = SIMD ∧
  ∀ l < SIMD, match act[l]!, actC[l]! with
    | none, none => True
    | some as, some ac => SVsOK V as.toList ac.toList
    | _, _ => False

def MmaMOK (ak : FKind) (V : Nat → PBV) (mS : Array (Array Arg)) (mC : Array (Array UInt64)) : Prop :=
  mS.size = 3 ∧ mC.size = 3 ∧
  ∀ i < 3, mS[i]!.size = 64 ∧ mC[i]!.size = 64 ∧
    ∀ p < 64, Int.u64 (mS[i]![p]!.val V ak.bits) = mC[i]![p]!

/-- Shared concrete lane-active predicate. -/
def cLaneOn (act : Array (Option (Array Val))) (l : Nat) : Bool :=
  match act[l]? with | some (some _) => true | _ => false

/-- Shared concrete lane-operand lookup with customizable missing-operand message. -/
def cArgMsg (act : Array (Option (Array Val))) (l k : Nat) (missingMsg : String) : R Val :=
  match act[l]? with
  | some (some a) => match a[k]? with
    | some v => pure v
    | none => throw (.unsupported missingMsg)
  | _ => throw (.unsupported "operand of an inactive lane")

def mmaOpndC (actC : Array (Option (Array Val))) (l i : Nat) : R Val :=
  cArgMsg actC l i "simdgroup_matrix multiply_accumulate operands"

def mmaStepE (rk ak : FKind) (p0 i : Nat) (m : Array (Array UInt64)) (poison undef : Bool)
    (es : Array Val) (e : Nat) : R (Array (Array UInt64) × Bool × Bool) := do
  let (x, poison, undef) ← match es[e]? with
    | some (.flt k x) =>
      if k == ak then pure (x, poison, undef)
      else if ak == .float && (k == .half || k == .bfloat) then
        pure (Float.cvtR k .float (Float.roundE .float) x, poison, undef)
      else throw (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}")
    | some (.poison _) => pure (0, true, undef)
    | some (.undef _) => pure (0, poison, true)
    | _ => throw (.unsupported "simdgroup_matrix operand element")
  pure (m.modify i (·.set! (p0 + e) x), poison, undef)

/-! ## `SM` run lemmas & parametric loop combinators -/

section SMRun
variable {α β : Type}

theorem sm_bind_ok {m : SM α} {f : α → SM β} {s s'' : SS} {b : β}
    (h : (m >>= f).run s = .ok (b, s'')) :
    ∃ a s', m.run s = .ok (a, s') ∧ (f a).run s' = .ok (b, s'') :=
  ProofUtil.stateExcept_bind_ok h

theorem sm_pure_ok {a b : α} {s s' : SS} (h : (pure a : SM α).run s = .ok (b, s')) :
    b = a ∧ s' = s :=
  ProofUtil.stateExcept_pure_ok h

theorem sm_throw_ok {e : String} {b : α} {s s' : SS}
    (h : (throw e : SM α).run s = .ok (b, s')) : False :=
  ProofUtil.stateExcept_throw_ok h

theorem sm_unsup_ok {e : String} {b : α} {s s' : SS}
    (h : (unsup e : SM α).run s = .ok (b, s')) : False := sm_throw_ok h

theorem sm_unsup_bind_ok {e : String} {f : α → SM β} {b : β} {s s' : SS}
    (h : (unsup e >>= f).run s = .ok (b, s')) : False :=
  sm_unsup_ok (sm_bind_ok h).choose_spec.choose_spec.1

theorem sm_ite_unsup_ok {P : Prop} [Decidable P] {e : String} {m rest : SM α} {b : α} {s s' : SS}
    (h : (if P then m else (unsup e >>= fun (_ : PUnit) => rest)).run s = .ok (b, s')) :
    P ∧ m.run s = .ok (b, s') := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact (sm_unsup_bind_ok h).elim

theorem sm_ite_unsup_left_ok {P : Prop} [Decidable P] {e : String} {m rest : SM α} {b : α} {s s' : SS}
    (h : (if P then (unsup e >>= fun (_ : PUnit) => rest) else m).run s = .ok (b, s')) :
    ¬ P ∧ m.run s = .ok (b, s') := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact (sm_unsup_bind_ok h).elim
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

theorem sm_liftD_ok {f : Dag → Dag × Arg} {a : Arg} {s s' : SS}
    (h : (liftD f).run s = .ok (a, s')) :
    f s.dag = (s'.dag, a) ∧ s'.obls = s.obls := by
  simp only [liftD, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem sm_modify_push_ok {a : Arg} {why : String} {u : Unit} {s s' : SS}
    (h : (modify (fun s : SS => { s with obls := s.obls.push (a, why) }) : SM Unit).run s = .ok (u, s')) :
    SLe s s' ∧ ∀ e, Good e s' → holds e.V a := by
  have h' := ProofUtil.stateExcept_modify_ok h; subst h'
  exact ⟨⟨Dag.Sub.refl _, fun _ hx => Array.mem_push.mpr (.inl hx)⟩,
    fun e hg => hg.2 (a, why) (Array.mem_push.mpr (.inr rfl))⟩

theorem sm_oblige_ok {a : Arg} {why : String} {u : Unit} {s s' : SS}
    (h : (oblige a why).run s = .ok (u, s')) :
    SLe s s' ∧ ∀ e, Good e s' → holds e.V a := by
  unfold oblige at h
  cases a with
  | imm v =>
    rcases v with _ | (_ | _)
    · exact sm_modify_push_ok h
    · obtain ⟨-, rfl⟩ := sm_pure_ok h
      exact ⟨SLe.refl _, fun _ _ => by simp [holds, Arg.val]⟩
    · exact sm_modify_push_ok h
  | node _ => exact sm_modify_push_ok h

theorem sm_or1_ok {a b r : Arg} {s s' : SS}
    (h : (liftD (·.or1 a b)).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ holds e.V a ∨ holds e.V b) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := or1_val hf
  exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_imp_ok {a b r : Arg} {s s' : SS}
    (h : (liftD (·.imp a b)).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ (holds e.V a → holds e.V b)) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := imp_val hf
  exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_not1_ok {a r : Arg} {s s' : SS}
    (h : (not1 a).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ ¬ holds e.V a) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := not1_val hf
  exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_and1_ok {a b r : Arg} {s s' : SS}
    (h : (and1 a b).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ holds e.V a ∧ holds e.V b) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := and1_val hf
  exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_eq_ok {w : Nat} {a b r : Arg} {s s' : SS}
    (h : (eqN w a b).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ a.val e.V w = b.val e.V w) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := eq_val hf
  exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_bin_ok {op : Symb.Op} (hn : op ≠ .var) {w : Nat} {a b r : Arg} {s s' : SS}
    (h : (bin op w a b).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → r.val e.V w = ({ op, w, a, b } : Node).sem 0 (fun _ => 0) e.V := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := bin_val hn hf
  exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_cmp_ok {op : Symb.Op} (hn : op ≠ .var) {aw : Nat} {a b r : Arg} {s s' : SS}
    (h : (cmp op aw a b).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → r.val e.V 1 = ({ op, w := 1, aw, a, b } : Node).sem 0 (fun _ => 0) e.V := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := cmp_val hn hf
  exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_ite_ok {w : Nat} {c a b r : Arg} {s s' : SS}
    (h : (ite w c a b).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' →
      r.val e.V w = cond ((c.val e.V 1).getLsbD 0) (a.val e.V w) (b.val e.V w) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := ite_val hf
  exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_mapM_ok {γ : Type} {f : γ → SM β}
    {l : List γ} {s : SS} {r : List β} {s' : SS}
    (h : (l.mapM f).run s = .ok (r, s'))
    (P : γ → β → SS → Prop)
    (hmono : ∀ x b s s', P x b s → SLe s s' → P x b s')
    (hf : ∀ x ∈ l, ∀ s0 b s1, SLe s s0 → (f x).run s0 = .ok (b, s1) → SLe s0 s1 ∧ P x b s1) :
    SLe s s' ∧ r.length = l.length ∧
    ∀ i (h1 : i < r.length) (h2 : i < l.length), P l[i] r[i] s' :=
  ProofUtil.stateExcept_mapM_ok SLe.refl (fun h1 h2 => h1.trans h2) h P hmono hf

theorem sm_foldlM_ok {γ : Type} {f : β → γ → SM β} (l0 : List γ) (P : List γ → β → SS → Prop)
    (hf : ∀ xs x rest b s b' s', xs ++ x :: rest = l0 → P xs b s → (f b x).run s = .ok (b', s') →
      SLe s s' ∧ P (xs ++ [x]) b' s') :
    ∀ (l xs : List γ) (b : β) (s : SS) (r : β) (s' : SS), xs ++ l = l0 → P xs b s →
      (l.foldlM f b).run s = .ok (r, s') → SLe s s' ∧ P (xs ++ l) r s' :=
  ProofUtil.stateExcept_foldlM_ok SLe.refl (fun h1 h2 => h1.trans h2) l0 P hf

theorem r_bind_ok {a : α} {f : α → R β} : ((.ok a : R α) >>= f) = f a := rfl

/-- Parametric simulation of `List.foldlM` in `SM` against `List.foldlM` in `R`. -/
theorem sm_foldlM_sim_R {Ctx αS αC γ : Type} (l0 : List γ)
    (Valid : SEnv → Ctx → Prop) (Shape : αS → Prop) {fS : αS → γ → SM αS}
    {initS resS : αS} {ss ss' : SS}
    (hInitS : Shape initS)
    (hRun : (l0.foldlM fS initS).run ss = .ok (resS, ss'))
    (fC : Ctx → αC → γ → R αC)
    (Rel : List γ → SEnv → Ctx → αS → αC → Prop)
    (hStep : ∀ done x rest accS s accS' s', done ++ x :: rest = l0 → Shape accS →
      (fS accS x).run s = .ok (accS', s') →
      SLe s s' ∧ Shape accS' ∧
      ∀ e ctx, Good e s' → Valid e ctx → ∀ accC, Rel done e ctx accS accC →
        ∃ accC', fC ctx accC x = .ok accC' ∧ Rel (done ++ [x]) e ctx accS' accC') :
    SLe ss ss' ∧ Shape resS ∧
    ∀ e ctx, Good e ss' → Valid e ctx → ∀ initC, Rel [] e ctx initS initC →
      ∃ resC, l0.foldlM (fC ctx) initC = .ok resC ∧ Rel l0 e ctx resS resC := by
  have hfold := sm_foldlM_ok l0
    (fun done accS s => Shape accS ∧
      ∀ e ctx, Good e s → Valid e ctx → ∀ initC, Rel [] e ctx initS initC →
        ∃ accC, done.foldlM (fC ctx) initC = .ok accC ∧ Rel done e ctx accS accC)
    (fun done x rest accS s accS' s' hdone ⟨hSh, hprev⟩ hst => by
      obtain ⟨hle, hSh', hst'⟩ := hStep done x rest accS s accS' s' hdone hSh hst
      refine ⟨hle, hSh', fun e ctx hge hv initC hRel0 => ?_⟩
      obtain ⟨accC, hrunC, hRel⟩ := hprev e ctx (hge.mono hle) hv initC hRel0
      obtain ⟨accC', hfC, hRel'⟩ := hst' e ctx hge hv accC hRel
      refine ⟨accC', ?_, hRel'⟩
      rw [List.foldlM_append, hrunC, r_bind_ok, List.foldlM_cons, hfC, r_bind_ok]; rfl)
    l0 [] initS ss resS ss' rfl
    ⟨hInitS, fun _ _ _ _ initC hRel0 => ⟨initC, rfl, hRel0⟩⟩ hRun
  simpa only [List.nil_append] using hfold

/-- Parametric simulation of `List.foldlM` in `SM` against pure `List.foldl`. -/
theorem sm_foldlM_sim_pure {Ctx αS αC γ : Type} (l0 : List γ)
    (Valid : SEnv → Ctx → Prop) (Shape : αS → Prop) {fS : αS → γ → SM αS}
    {initS resS : αS} {ss ss' : SS}
    (hInitS : Shape initS)
    (hRun : (l0.foldlM fS initS).run ss = .ok (resS, ss'))
    (fC : Ctx → αC → γ → αC)
    (Rel : List γ → SEnv → Ctx → αS → αC → Prop)
    (hStep : ∀ done x rest accS s accS' s', done ++ x :: rest = l0 → Shape accS →
      (fS accS x).run s = .ok (accS', s') →
      SLe s s' ∧ Shape accS' ∧
      ∀ e ctx, Good e s' → Valid e ctx → ∀ accC, Rel done e ctx accS accC →
        Rel (done ++ [x]) e ctx accS' (fC ctx accC x)) :
    SLe ss ss' ∧ Shape resS ∧
    ∀ e ctx, Good e ss' → Valid e ctx → ∀ initC, Rel [] e ctx initS initC →
      Rel l0 e ctx resS (l0.foldl (fC ctx) initC) := by
  have hfold := sm_foldlM_ok l0
    (fun done accS s => Shape accS ∧
      ∀ e ctx, Good e s → Valid e ctx → ∀ initC, Rel [] e ctx initS initC →
        Rel done e ctx accS (done.foldl (fC ctx) initC))
    (fun done x rest accS s accS' s' hdone ⟨hSh, hprev⟩ hst => by
      obtain ⟨hle, hSh', hst'⟩ := hStep done x rest accS s accS' s' hdone hSh hst
      refine ⟨hle, hSh', fun e ctx hge hv initC hRel0 => ?_⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hst' e ctx hge hv _ (hprev e ctx (hge.mono hle) hv initC hRel0))
    l0 [] initS ss resS ss' rfl
    ⟨hInitS, fun _ _ _ _ _ hRel0 => hRel0⟩ hRun
  simpa only [List.nil_append] using hfold

end SMRun

/-! ## `forIn` / `foldlM` bridges & `ActOK` lane lemmas -/

theorem forIn_list_except {α β : Type} (l : List α) (f : α → β → R β) (b : β) :
    (forIn (m := R) l b fun x acc => do pure (.yield (← f x acc))) =
      l.foldlM (fun acc x => f x acc) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forIn_cons, List.foldlM_cons, bind, Except.bind]
    cases f x b with | error _ => rfl | ok b' => exact ih b'

theorem forIn_range_except_eq {α : Type} (n : Nat)
    (g : Nat → α → R (ForInStep α)) (f : Nat → α → R α) (a : α)
    (h : ∀ i acc, g i acc = (f i acc >>= fun a' => pure (.yield a'))) :
    forIn (m := R) [0:n] a g = (List.range n).foldlM (fun acc i => f i acc) a := by
  have h1 := Std.Legacy.Range.forIn_eq_forIn_range' (m := R) (r := [0:n]) (init := a)
    (f := fun i acc => do pure (.yield (← f i acc)))
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h1
  rw [← forIn_list_except (List.range n) f a, List.range_eq_range', ← h1]
  congr 1; funext i acc; exact h i acc

theorem forIn_range'_id {α : Type} (n : Nat) (f : Nat → α → α) (a : α) :
    (forIn [0:n] a (fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))).run =
      (List.range n).foldl (fun acc i => f i acc) a := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [0:n]) (init := a)
    (f := fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  rw [h, ← List.range_eq_range']
  have hr := ProofUtil.forIn_range'_id_yield (f := fun acc i => f i acc) 0 n a
  rwa [← List.range_eq_range'] at hr

theorem actOK_on {V : Nat → PBV} {act : Array (Option (Array SV))}
    {actC : Array (Option (Array Val))} (ha : ActOK V act actC) (l : Nat) :
    symLaneOn act l = cLaneOn actC l := by
  obtain ⟨hsz1, hsz2, hlanes⟩ := ha
  unfold symLaneOn cLaneOn
  by_cases hl : l < SIMD
  · have h := hlanes l hl
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
    rw [getElem!_pos act l (by omega), getElem!_pos actC l (by omega)] at h
    cases h1 : act[l]'(by omega) <;> cases h2 : actC[l]'(by omega) <;> rw [h1, h2] at h <;> first | rfl | exact h.elim
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]; rfl

theorem actOK_lane_some {V : Nat → PBV} {act : Array (Option (Array SV))}
    {actC : Array (Option (Array Val))} (ha : ActOK V act actC) {l : Nat} {a : Array SV}
    (hactl : act[l]? = some (some a)) :
    l < SIMD ∧ ∃ ac : Array Val, actC[l]? = some (some ac) ∧ a.size = ac.size ∧ SVsOK V a.toList ac.toList := by
  obtain ⟨hsz1, hsz2, hlanes⟩ := ha
  have hl : l < SIMD := by
    cases Nat.lt_or_ge l SIMD with
    | inl h => exact h
    | inr h => simp [Array.getElem?_eq_none (by omega : act.size ≤ l)] at hactl
  have hok := hlanes l hl
  rw [Array.getElem?_eq_getElem (by omega)] at hactl
  rw [getElem!_pos act l (by omega), Option.some.inj hactl, getElem!_pos actC l (by omega)] at hok
  cases h2 : actC[l]'(by omega) with
  | none => rw [h2] at hok; exact hok.elim
  | some ac =>
    rw [h2] at hok
    exact ⟨hl, ac, by rw [Array.getElem?_eq_getElem (by omega), h2], by simpa using SVsOK.length hok, hok⟩

theorem symArgMsg_ok_iff {act : Array (Option (Array SV))} {l k : Nat} {msg : String}
    {sv : SV} {s s' : SS} :
    (symArgMsg act l k msg).run s = .ok (sv, s') ↔
      s' = s ∧ ∃ a, act[l]? = some (some a) ∧ a[k]? = some sv := by
  unfold symArgMsg
  constructor
  · intro h
    cases h1 : act[l]? with
    | none => rw [h1] at h; exact (sm_unsup_ok h).elim
    | some o =>
      cases o with
      | none => rw [h1] at h; exact (sm_unsup_ok h).elim
      | some a =>
        rw [h1] at h; dsimp only at h
        cases h2 : a[k]? with
        | none => rw [h2] at h; exact (sm_unsup_ok h).elim
        | some v => rw [h2] at h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h; exact ⟨rfl, a, rfl, h2⟩
  · rintro ⟨rfl, a, h1, h2⟩; rw [h1]; dsimp only; rw [h2]; rfl

theorem argMsg_pure_state {act : Array (Option (Array SV))} {l k : Nat} {msg : String}
    {sv : SV} {s s' : SS} (h : (symArgMsg act l k msg).run s = .ok (sv, s')) : s' = s :=
  (symArgMsg_ok_iff.mp h).1

theorem arg_pure_state {act : Array (Option (Array SV))} {l k : Nat} {sv : SV} {s s' : SS}
    (h : (symArg act l k).run s = .ok (sv, s')) : s' = s :=
  argMsg_pure_state h

theorem sm_argMsg_ok {act : Array (Option (Array SV))} {actC : Array (Option (Array Val))}
    {V : Nat → PBV} (ha : ActOK V act actC) {l k : Nat} {msg : String} {sv : SV} {s s' : SS}
    (h : (symArgMsg act l k msg).run s = .ok (sv, s')) :
    s' = s ∧ l < SIMD ∧ (act[l]!).isSome = true ∧
    ∃ vc : Val, cArgMsg actC l k msg = .ok vc ∧ SVOK V sv vc := by
  obtain ⟨rfl, as, h1, h2⟩ := symArgMsg_ok_iff.mp h
  obtain ⟨hl, ac, h1C, hlen, hok⟩ := actOK_lane_some ha h1
  have hk : k < as.size := by
    cases Nat.lt_or_ge k as.size with | inl h => exact h | inr h => simp [Array.getElem?_eq_none h] at h2
  have hsv : as[k] = sv := by simpa [Array.getElem?_eq_getElem hk] using h2
  have hactl : (act[l]!).isSome = true := by
    rw [getElem!_pos act l (by rw [ha.1]; exact hl)]
    rw [Array.getElem?_eq_getElem (by rw [ha.1]; exact hl)] at h1; rw [Option.some.inj h1]; rfl
  refine ⟨rfl, hl, hactl, ac[k]'(by omega),
    by unfold cArgMsg; rw [h1C]; dsimp only; rw [Array.getElem?_eq_getElem (by omega)]; rfl, ?_⟩
  have := SVsOK.getElem hok k (by simpa using hk) (by simp; omega)
  simpa [Array.getElem_toList, hsv] using this

theorem u64_eq_ofNat_toNat {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    UInt64.ofNat x.toNat = Int.u64 x := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat hw, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hw))]

theorem sm_opq_u64_ok {o : Opq} {a b c r : Arg} {ss ss' : SS}
    (hw : o.width ≤ 64) (ha : o.argWidth 0 ≤ 64) (hb : o.argWidth 1 ≤ 64) (hc : o.argWidth 2 ≤ 64)
    (h : (opq o a b c).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' →
      Int.u64 (r.val e.V o.width) =
        o.eval (Int.u64 (a.val e.V (o.argWidth 0))) (Int.u64 (b.val e.V (o.argWidth 1)))
          (Int.u64 (c.val e.V (o.argWidth 2))) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
  refine ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => ?_⟩
  have heq := u64_opq_eq hw ha hb hc (hv e.V e.m0 e.mf hg.1)
  simpa only [Opq.evalA, u64_eq_ofNat_toNat ha, u64_eq_ofNat_toNat hb, u64_eq_ofNat_toNat hc] using heq

theorem list_foldl_take_step {α β : Type} [Inhabited α] [Inhabited β]
    {done rest l : List α} {x : α} {xsC : Array β}
    (hdone : done ++ x :: rest = l) (hsz : xsC.size = l.length) :
    done.length < l.length ∧ x = l[done.length]! ∧
    xsC.toList.take (done.length + 1) = xsC.toList.take done.length ++ [xsC[done.length]!] := by
  have hlen : done.length < l.length := by have := congrArg List.length hdone; simp at this; omega
  refine ⟨hlen, ?_, ?_⟩
  · have hget := congrArg (fun u => u[done.length]?) hdone
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_eq_getElem hlen] at hget
    rw [getElem!_pos l done.length hlen]; exact Option.some.inj hget
  · rw [List.take_add_one, getElem!_pos xsC done.length (by omega)]
    simp [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : done.length < xsC.size)]

end AIRLean.Prove
