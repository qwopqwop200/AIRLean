import AIRLean.IR.EvalDomainDefs
import AIRLean.Sem.Concrete
import AIRLean.Sem.Int
import AIRLean.Sem.Eval
import AIRLean.IR.ProofUtil

/-!
# Shared Abstract Evaluation Domain Simulation Proofs (`AIRLean.IR.EvalDomain`)

Proof-only module (NEVER imported by `AirleanBin`). Provides parametric `RelEnv`/`MonoStateT`
simulation, concrete `Sem.Val` instances, and simulation theorems for vector lifting, shuffle,
aggregate, select, multi-index GEP, derived integer intrinsics, and CFG/phi/switch evaluation.
-/

namespace AIRLean.IR.EvalDomain
open AIRLean.IR AIRLean.Sem

/-! ## 1. Container Simulation Relations -/

def ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ ListRel R as bs
  | _, _ => False

def ArrRel {α β : Type} (R : α → β → Prop) (xs : Array α) (ys : Array β) : Prop :=
  xs.size = ys.size ∧ ∀ i (h1 : i < xs.size) (h2 : i < ys.size), R xs[i] ys[i]

theorem listRel_length {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (listRel_length h)
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem listRel_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys →
      ∀ i (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i]
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, ⟨h0, _⟩, 0, _, _ => h0
  | _ :: _, _ :: _, ⟨_, htl⟩, i + 1, h1, h2 =>
    listRel_getElem htl i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => False.elim h

theorem arrRel_of_listRel {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : ArrRel R xs.toArray ys.toArray :=
  ⟨by simp [listRel_length h], fun i h1 h2 => by
    simpa using listRel_getElem h i (by simpa using h1) (by simpa using h2)⟩

theorem arrRel_empty {α β : Type} {R : α → β → Prop} {n : Nat} :
    ArrRel R (Array.mkEmpty n : Array α) (Array.mkEmpty n : Array β) :=
  ⟨by simp, fun _ h1 _ => by simp at h1⟩

theorem arrRel_push {α β : Type} {R : α → β → Prop} {xs : Array α} {ys : Array β}
    {x : α} {y : β} (h : ArrRel R xs ys) (hxy : R x y) :
    ArrRel R (xs.push x) (ys.push y) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  rw [Array.size_push] at h1 h2
  by_cases hi : i < xs.size
  · have hi2 : i < ys.size := h.1 ▸ hi
    rw [Array.getElem_push_lt hi, Array.getElem_push_lt hi2]; exact h.2 i hi hi2
  · have heq : i = xs.size := by omega
    subst heq
    rw [Array.getElem_push_eq]
    simp [h.1, Array.getElem_push_eq, hxy]

theorem arrRel_set {α β : Type} {R : α → β → Prop} {xs : Array α} {ys : Array β}
    (h : ArrRel R xs ys) {i : Nat} (h1 : i < xs.size) (h2 : i < ys.size)
    {x : α} {y : β} (hxy : R x y) :
    ArrRel R (xs.set i x h1) (ys.set i y h2) := by
  refine ⟨by simp [h.1], fun j hj1 hj2 => ?_⟩
  rw [Array.getElem_set, Array.getElem_set]
  split; · exact hxy
  · exact h.2 j (by simpa using hj1) (by simpa using hj2)

theorem arrRel_setIfInBounds {α β : Type} {R : α → β → Prop} {xs : Array α} {ys : Array β}
    (h : ArrRel R xs ys) (d : Nat) {x : α} {y : β} (hxy : R x y) :
    ArrRel R (xs.setIfInBounds d x) (ys.setIfInBounds d y) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have h1' : i < xs.size := by simpa using h1
  have h2' : i < ys.size := by simpa using h2
  rw [Array.getElem_setIfInBounds h1', Array.getElem_setIfInBounds h2']
  split; · exact hxy
  · exact h.2 i h1' h2'

theorem arrRel_replicate {α β : Type} {R : α → β → Prop} {x : α} {y : β}
    (n : Nat) (hxy : R x y) :
    ArrRel R (Array.replicate n x) (Array.replicate n y) :=
  ⟨by simp, fun _ _ _ => by simpa using hxy⟩

/-! ## 2. Parametric Simulation Environment (`RelEnv`) & Monad Specializations -/

structure RelEnv (M : Type → Type) [Monad M] (V : Type) where
  RVal : V → Sem.Val → Prop
  RM : ∀ {α β : Type}, M α → (α → β → Prop) → Sem.R β → Prop
  rel_pure : ∀ {α β : Type} {a : α} {b : β} {P : α → β → Prop},
    P a b → RM (pure a) P (.ok b)
  rel_bind : ∀ {α β γ δ : Type} {ma : M α} {f : α → M β} {rc : Sem.R γ} {g : γ → Sem.R δ}
    {P : α → γ → Prop} {Q : β → δ → Prop},
    RM ma P rc → (∀ a c, P a c → RM (f a) Q (g c)) → RM (ma >>= f) Q (rc >>= g)
  rel_weaken : ∀ {α β : Type} {ma : M α} {P Q : α → β → Prop} {rc : Sem.R β},
    RM ma P rc → (∀ a b, P a b → Q a b) → RM ma Q rc

structure MonoStateT {σ : Type} (Step : σ → σ → Prop) (ε α : Type) where
  run : StateT σ (Except ε) α
  mono : ∀ s a s', run.run s = .ok (a, s') → Step s s'

@[instance_reducible] def MonoStateT.instMonad {σ ε : Type} {Step : σ → σ → Prop}
    (hRefl : ∀ s, Step s s) (hTrans : ∀ a b c, Step a b → Step b c → Step a c) :
    Monad (MonoStateT Step ε) where
  pure a := ⟨pure a, fun s _ s' h => by
    simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ hRefl s⟩
  bind m f := ⟨m.run >>= fun a => (f a).run, fun s b s'' h => by
    simp only [bind, StateT.bind, StateT.run, Except.bind] at h
    cases hm : m.run s with
    | error _ => rw [hm] at h; cases h
    | ok p => rw [hm] at h; exact hTrans s p.2 s'' (m.mono s p.1 p.2 hm) ((f p.1).mono p.2 b s'' h)⟩

namespace RelEnv

def ofExcept {ε V : Type} (RVal : V → Sem.Val → Prop) : RelEnv (Except ε) V where
  RVal := RVal
  RM ma P rc := ∀ a, ma = .ok a → ∃ b, rc = .ok b ∧ P a b
  rel_pure h _ ha := by cases ha; exact ⟨_, rfl, h⟩
  rel_bind hma hf b hb := by
    obtain ⟨a, ha, hfa⟩ := ProofUtil.except_bind_ok.mp hb
    obtain ⟨c, hrc, hac⟩ := hma a ha
    obtain ⟨d, hgd, hbd⟩ := hf a c hac b hfa
    exact ⟨d, by rw [hrc]; exact hgd, hbd⟩
  rel_weaken hma hpq a ha := let ⟨b, hrc, hab⟩ := hma a ha; ⟨b, hrc, hpq a b hab⟩

def ofConcrete : RelEnv Sem.R Sem.Val := ofExcept Eq

def ofStateExcept {σ ε V : Type} (Inv : σ → Prop) (RVal : V → Sem.Val → Prop) :
    RelEnv (StateT σ (Except ε)) V where
  RVal := RVal
  RM ma P rc := ∀ s a s', Inv s → ma.run s = .ok (a, s') → Inv s' ∧ ∃ b, rc = .ok b ∧ P a b
  rel_pure h s a s' hs ha := by
    simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha; exact ⟨hs, _, rfl, h⟩
  rel_bind := fun {_ _ _ _ ma _ _ _ _ _} hma hf s b s'' hs hb => by
    simp only [bind, StateT.bind, StateT.run, Except.bind] at hb
    cases hm : ma s with
    | error _ => rw [hm] at hb; cases hb
    | ok p =>
      rw [hm] at hb
      obtain ⟨hs', c, hrc, hac⟩ := hma s p.1 p.2 hs hm
      obtain ⟨hs'', d, hgd, hbd⟩ := hf p.1 c hac p.2 b s'' hs' hb
      exact ⟨hs'', d, by rw [hrc]; exact hgd, hbd⟩
  rel_weaken hma hpq s a s' hs ha :=
    let ⟨hs', b, hrc, hab⟩ := hma s a s' hs ha; ⟨hs', b, hrc, hpq a b hab⟩

def ofEStateM {ε σ V : Type} (Inv : σ → Prop) (RVal : V → Sem.Val → Prop) :
    RelEnv (EStateM ε σ) V where
  RVal := RVal
  RM ma P rc := ∀ s a s', Inv s → ma.run s = .ok a s' → Inv s' ∧ ∃ b, rc = .ok b ∧ P a b
  rel_pure h s a s' hs ha := by
    simp only [pure, EStateM.pure, EStateM.run, EStateM.Result.ok.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha; exact ⟨hs, _, rfl, h⟩
  rel_bind hma hf s b s'' hs hb := by
    obtain ⟨a, s', ha, hfa⟩ := ProofUtil.estatem_bind_ok.mp hb
    obtain ⟨hs', c, hrc, hac⟩ := hma s a s' hs ha
    obtain ⟨hs'', d, hgd, hbd⟩ := hf a c hac s' b s'' hs' hfa
    exact ⟨hs'', d, by rw [hrc]; exact hgd, hbd⟩
  rel_weaken hma hpq s a s' hs ha :=
    let ⟨hs', b, hrc, hab⟩ := hma s a s' hs ha; ⟨hs', b, hrc, hpq a b hab⟩

def ofReaderStateExcept {ρ σ ε V : Type} (ctx : ρ) (Inv : σ → Prop)
    (RVal : V → Sem.Val → Prop) :
    RelEnv (ReaderT ρ (StateT σ (Except ε))) V where
  RVal := RVal
  RM ma P rc :=
    ∀ s a s', Inv s → (ma.run ctx).run s = .ok (a, s') → Inv s' ∧ ∃ b, rc = .ok b ∧ P a b
  rel_pure h s a s' hs ha := by
    simp only [pure, ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run,
      Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha; exact ⟨hs, _, rfl, h⟩
  rel_bind := fun {_ _ _ _ ma _ _ _ _ _} hma hf s b s'' hs hb => by
    simp only [bind, ReaderT.bind, StateT.bind, ReaderT.run, StateT.run, Except.bind] at hb
    cases hm : ma ctx s with
    | error _ => rw [hm] at hb; cases hb
    | ok p =>
      rw [hm] at hb
      obtain ⟨hs', c, hrc, hac⟩ := hma s p.1 p.2 hs hm
      obtain ⟨hs'', d, hgd, hbd⟩ := hf p.1 c hac p.2 b s'' hs' hb
      exact ⟨hs'', d, by rw [hrc]; exact hgd, hbd⟩
  rel_weaken hma hpq s a s' hs ha :=
    let ⟨hs', b, hrc, hab⟩ := hma s a s' hs ha; ⟨hs', b, hrc, hpq a b hab⟩

def ofBackwardStateExcept {σ ε V : Type} {Step : σ → σ → Prop}
    (hRefl : ∀ s, Step s s) (hTrans : ∀ a b c, Step a b → Step b c → Step a c)
    (Valid : σ → Prop) (hBack : ∀ s s', Step s s' → Valid s' → Valid s)
    (RVal : V → Sem.Val → Prop) :
    @RelEnv (MonoStateT Step ε) (MonoStateT.instMonad hRefl hTrans) V :=
  letI : Monad (MonoStateT Step ε) := MonoStateT.instMonad hRefl hTrans
  { RVal := RVal
    RM := fun ma P rc =>
      ∀ s a s', ma.run.run s = .ok (a, s') → Valid s' → ∃ b, rc = .ok b ∧ P a b
    rel_pure := fun h _ _ _ ha _ => by
      simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, _⟩ := ha; exact ⟨_, rfl, h⟩
    rel_bind := fun {_ _ _ _ ma f _ _ _ _} hma hf s b s'' hb hv'' => by
      change (ma.run >>= fun a => (f a).run).run s = .ok (b, s'') at hb
      simp only [bind, StateT.bind, StateT.run, Except.bind] at hb
      cases hm : ma.run s with
      | error _ => rw [hm] at hb; cases hb
      | ok p =>
        rw [hm] at hb
        obtain ⟨c, hrc, hac⟩ := hma s p.1 p.2 hm (hBack p.2 s'' ((f p.1).mono p.2 b s'' hb) hv'')
        obtain ⟨d, hgd, hbd⟩ := hf p.1 c hac p.2 b s'' hb hv''
        exact ⟨d, by rw [hrc]; exact hgd, hbd⟩
    rel_weaken := fun hma hpq s a s' ha hv =>
      let ⟨b, hrc, hab⟩ := hma s a s' ha hv; ⟨b, hrc, hpq a b hab⟩ }

end RelEnv

/-! ## 3. Core Combinator Simulation Lemmas -/

theorem mapListM_rel {M : Type → Type} [Monad M] {V α β γ δ : Type}
    (env : RelEnv M V) {P : α → β → Prop} {Q : γ → δ → Prop}
    {f : α → M γ} {g : β → Sem.R δ}
    (hf : ∀ a b, P a b → env.RM (f a) Q (g b)) :
    ∀ {xs : List α} {ys : List β}, ListRel P xs ys →
      env.RM (mapListM f xs) (ListRel Q) (mapListM g ys)
  | [], [], _ => env.rel_pure trivial
  | x :: xs, y :: ys, ⟨hxy, htl⟩ =>
    env.rel_bind (hf x y hxy) fun _ _ hzw =>
      env.rel_bind (mapListM_rel env hf htl) fun _ _ hzws =>
        env.rel_pure ⟨hzw, hzws⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem mapRangeGo_rel {M : Type → Type} [Monad M] {V α β : Type}
    (env : RelEnv M V) {Q : α → β → Prop} (n : Nat)
    {f : (i : Nat) → i < n → M α} {g : (i : Nat) → i < n → Sem.R β}
    (hf : ∀ i (hi : i < n), env.RM (f i hi) Q (g i hi)) :
    ∀ (k i : Nat), n - i ≤ k → ∀ {acc : Array α} {cacc : Array β},
      ArrRel Q acc cacc →
      env.RM (mapRangeGo n f i acc) (ArrRel Q) (mapRangeGo n g i cacc)
  | 0, i, hk, _, _, hacc => by
    unfold mapRangeGo; simp only [show ¬ i < n by omega, ↓reduceDIte]; exact env.rel_pure hacc
  | k + 1, i, hk, _, _, hacc => by
    unfold mapRangeGo
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte]
      exact env.rel_bind (hf i hi) fun _ _ hab =>
        mapRangeGo_rel env n hf k (i + 1) (by omega) (arrRel_push hacc hab)
    · simp only [hi, ↓reduceDIte]; exact env.rel_pure hacc

theorem mapRangeM_rel {M : Type → Type} [Monad M] {V α β : Type}
    (env : RelEnv M V) {Q : α → β → Prop} (n : Nat)
    {f : (i : Nat) → i < n → M α} {g : (i : Nat) → i < n → Sem.R β}
    (hf : ∀ i (hi : i < n), env.RM (f i hi) Q (g i hi)) :
    env.RM (mapRangeM n f) (ArrRel Q) (mapRangeM n g) :=
  mapRangeGo_rel env n hf n 0 (Nat.sub_le n 0) arrRel_empty

theorem mapRangeM_rel_eq {M : Type → Type} [Monad M] {V α β : Type}
    (env : RelEnv M V) {Q : α → β → Prop} {n1 n2 : Nat} (hn : n1 = n2)
    {f : (i : Nat) → i < n1 → M α} {g : (i : Nat) → i < n2 → Sem.R β}
    (hf : ∀ i (h1 : i < n1) (h2 : i < n2), env.RM (f i h1) Q (g i h2)) :
    env.RM (mapRangeM n1 f) (ArrRel Q) (mapRangeM n2 g) := by
  subst hn; exact mapRangeM_rel env n1 fun i hi => hf i hi hi

/-! ## 4. Concrete `Sem.Val` Instances -/

def concreteVecDomain : VecDomain Sem.Val Sem.R where
  asVec? | .vec xs => some xs | _ => none
  mkVec := .vec
  fail msg := .error (.unsupported msg)

def concreteAggDomain : AggDomain Sem.Val Sem.R where
  asAgg? | .agg fs => some fs | _ => none
  mkAgg := .agg
  fail msg := .error (.unsupported msg)

def concreteGepDomain : GepDomain (Nat × UInt64) Int Sem.R where
  zero := pure 0
  addConst acc off := pure (acc + off)
  addScaled acc wb sz := pure (acc + sextIdx wb.1 wb.2 * sz)

def concreteIntDomain : IntDomain Sem.Val Sem.R where
  constInt w v :=
    if 0 < w ∧ w ≤ 64 then pure (.int w (UInt64.ofNat v &&& mask w))
    else if okWide w then pure (wideOfNat w v)
    else .error (.unsupported s!"constInt i{w}")
  bin op w a b :=
    match a, b with
    | .int w1 x, .int w2 y =>
      if w1 == w && w2 == w && 0 < w && w ≤ 64 then Sem.Int.V.binS op {} w x y
      else .error (.unsupported "concreteIntDomain.bin widths")
    | .wide w1 lo1 hi1, .wide w2 lo2 hi2 =>
      if w1 == w && w2 == w && okWide w then Sem.Int.Wide.binS op {} w lo1 hi1 lo2 hi2
      else .error (.unsupported "concreteIntDomain.bin wide widths")
    | _, _ => .error (.unsupported "concreteIntDomain.bin operands")
  icmp p w a b :=
    match a, b with
    | .int w1 x, .int w2 y =>
      if w1 == w && w2 == w && 0 < w && w ≤ 64 then pure (Sem.Int.V.ofBool (Sem.Int.icmp p w x y))
      else .error (.unsupported "concreteIntDomain.icmp widths")
    | .wide w1 lo1 hi1, .wide w2 lo2 hi2 =>
      if w1 == w && w2 == w && okWide w then
        pure (Sem.Int.V.ofBool (Sem.Int.Wide.icmp p w lo1 hi1 lo2 hi2))
      else .error (.unsupported "concreteIntDomain.icmp wide widths")
    | _, _ => .error (.unsupported "concreteIntDomain.icmp operands")
  ite _ c t f :=
    match c with
    | .int 1 b => pure (if b &&& 1 != 0 then t else f)
    | _ => .error (.unsupported "concreteIntDomain.ite condition")
  resize w1 w2 signed x :=
    if w1 == w2 then
      match x with
      | .int w' b =>
        if w' == w1 && 0 < w1 && w1 ≤ 64 then pure (.int w1 b)
        else .error (.unsupported "concreteIntDomain.resize width")
      | .wide w' lo hi =>
        if w' == w1 && okWide w1 then pure (.wide w1 lo hi)
        else .error (.unsupported "concreteIntDomain.resize wide width")
      | _ => .error (.unsupported "concreteIntDomain.resize operand")
    else if w1 < w2 then Sem.Concrete.icast (if signed then .sext else .zext) (.int w1) (.int w2) x
    else Sem.Concrete.icast .trunc (.int w1) (.int w2) x
  extractBit w i x :=
    match x with
    | .int w' b =>
      if w' == w && 0 < w && w ≤ 64 && i < w then pure (.int 1 ((b >>> i.toUInt64) &&& 1))
      else .error (.unsupported "concreteIntDomain.extractBit")
    | .wide w' lo hi =>
      if w' == w && okWide w && i < w then
        pure (.int 1 (if i < 64 then (lo >>> i.toUInt64) &&& 1 else (hi >>> (i - 64).toUInt64) &&& 1))
      else .error (.unsupported "concreteIntDomain.extractBit wide")
    | _ => .error (.unsupported "concreteIntDomain.extractBit operand")

def concreteCfgDomain {R : Type} (cMatch : Sem.Val → Int → Bool) :
    CfgDomain Sem.Val Bool R Sem.R where
  matchCase v k := pure (if cMatch v k then .yes else .no)
  branch b t f := pure (if b then t else f)

/-! ## 5. Vector, Shuffle, Aggregate, and Select Simulation Theorems -/

structure VecDomainRel {M : Type → Type} [Monad M] {V : Type}
    (env : RelEnv M V) (D : VecDomain V M) : Prop where
  asVec_some : ∀ {v cv xs}, env.RVal v cv → D.asVec? v = some xs →
    ∃ cxs, cv = .vec cxs ∧ ArrRel env.RVal xs cxs
  asVec_none : ∀ {v cv}, env.RVal v cv → D.asVec? v = none →
    concreteVecDomain.asVec? cv = none
  mkVec_rel : ∀ {xs cxs}, ArrRel env.RVal xs cxs → env.RVal (D.mkVec xs) (.vec cxs)
  fail_rel : ∀ msg rc, env.RM (D.fail msg) env.RVal rc

structure AggDomainRel {M : Type → Type} [Monad M] {V : Type}
    (env : RelEnv M V) (D : AggDomain V M) : Prop where
  asAgg_some : ∀ {v cv fs}, env.RVal v cv → D.asAgg? v = some fs →
    ∃ cfs, cv = .agg cfs ∧ ArrRel env.RVal fs cfs
  asAgg_none : ∀ {v cv}, env.RVal v cv → D.asAgg? v = none →
    concreteAggDomain.asAgg? cv = none
  mkAgg_rel : ∀ {fs cfs}, ArrRel env.RVal fs cfs → env.RVal (D.mkAgg fs) (.agg cfs)
  fail_rel : ∀ msg rc, env.RM (D.fail msg) env.RVal rc

theorem liftVec1M_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    {f : V → M V} {cf : Sem.Val → Sem.R Sem.Val}
    (hf : ∀ x cx, env.RVal x cx → env.RM (f x) env.RVal (cf cx))
    {x : V} {cx : Sem.Val} (hx : env.RVal x cx) :
    env.RM (liftVec1M D f x) env.RVal (liftVec1M concreteVecDomain cf cx) := by
  unfold liftVec1M
  cases hv : D.asVec? x with
  | none => rw [hD.asVec_none hx hv]; exact hf x cx hx
  | some xs =>
    obtain ⟨cxs, rfl, hxs⟩ := hD.asVec_some hx hv; simp only [concreteVecDomain]
    exact env.rel_bind (mapRangeM_rel_eq env hxs.1 fun i h1 h2 => hf xs[i] cxs[i] (hxs.2 i h1 h2))
      fun _ _ hout => env.rel_pure (hD.mkVec_rel hout)

theorem liftVec2M_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    {f : V → V → M V} {cf : Sem.Val → Sem.Val → Sem.R Sem.Val}
    (hf : ∀ x cx y cy, env.RVal x cx → env.RVal y cy → env.RM (f x y) env.RVal (cf cx cy))
    {x y : V} {cx cy : Sem.Val} (hx : env.RVal x cx) (hy : env.RVal y cy) :
    env.RM (liftVec2M D f x y) env.RVal (liftVec2M concreteVecDomain cf cx cy) := by
  unfold liftVec2M
  cases hvx : D.asVec? x with
  | none =>
    rw [hD.asVec_none hx hvx]
    cases hvy : D.asVec? y with
    | none => rw [hD.asVec_none hy hvy]; exact hf x cx y cy hx hy
    | some _ => exact hD.fail_rel _ _
  | some xs =>
    cases hvy : D.asVec? y with
    | none => exact hD.fail_rel _ _
    | some ys =>
      obtain ⟨cxs, rfl, hxs⟩ := hD.asVec_some hx hvx
      obtain ⟨cys, rfl, hys⟩ := hD.asVec_some hy hvy
      simp only [concreteVecDomain]
      by_cases hlen : xs.size = ys.size
      · have hclen : cxs.size = cys.size := by rw [← hxs.1, ← hys.1]; exact hlen
        simp only [hlen, hclen, ↓reduceDIte]
        exact env.rel_bind
          (mapRangeM_rel_eq env hxs.1 fun i h1 h2 =>
            hf xs[i] cxs[i] (ys[i]'(hlen ▸ h1)) (cys[i]'(hclen ▸ h2))
              (hxs.2 i h1 h2) (hys.2 i (hlen ▸ h1) (hclen ▸ h2)))
          fun _ _ hout => env.rel_pure (hD.mkVec_rel hout)
      · simp only [hlen, ↓reduceDIte]; exact hD.fail_rel _ _

theorem liftVec3M_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    {f : V → V → V → M V} {cf : Sem.Val → Sem.Val → Sem.Val → Sem.R Sem.Val}
    (hf : ∀ x cx y cy z cz, env.RVal x cx → env.RVal y cy → env.RVal z cz →
      env.RM (f x y z) env.RVal (cf cx cy cz))
    {x y z : V} {cx cy cz : Sem.Val}
    (hx : env.RVal x cx) (hy : env.RVal y cy) (hz : env.RVal z cz) :
    env.RM (liftVec3M D f x y z) env.RVal (liftVec3M concreteVecDomain cf cx cy cz) := by
  unfold liftVec3M
  cases hvx : D.asVec? x with
  | none =>
    cases hvy : D.asVec? y with
    | none =>
      cases hvz : D.asVec? z with
      | none =>
        rw [hD.asVec_none hx hvx, hD.asVec_none hy hvy, hD.asVec_none hz hvz]
        exact hf x cx y cy z cz hx hy hz
      | some _ => exact hD.fail_rel _ _
    | some _ => exact hD.fail_rel _ _
  | some xs =>
    cases hvy : D.asVec? y with
    | none => exact hD.fail_rel _ _
    | some ys =>
      cases hvz : D.asVec? z with
      | none => exact hD.fail_rel _ _
      | some zs =>
        obtain ⟨cxs, rfl, hxs⟩ := hD.asVec_some hx hvx
        obtain ⟨cys, rfl, hys⟩ := hD.asVec_some hy hvy
        obtain ⟨czs, rfl, hzs⟩ := hD.asVec_some hz hvz
        simp only [concreteVecDomain]
        by_cases hlen : xs.size = ys.size ∧ ys.size = zs.size
        · have hclen : cxs.size = cys.size ∧ cys.size = czs.size :=
            ⟨by rw [← hxs.1, ← hys.1]; exact hlen.1, by rw [← hys.1, ← hzs.1]; exact hlen.2⟩
          simp only [hlen, hclen, ↓reduceDIte]
          exact env.rel_bind
            (mapRangeM_rel_eq env hxs.1 fun i h1 h2 =>
              hf xs[i] cxs[i] (ys[i]'(hlen.1 ▸ h1)) (cys[i]'(hclen.1 ▸ h2))
                (zs[i]'(hlen.2 ▸ hlen.1 ▸ h1)) (czs[i]'(hclen.2 ▸ hclen.1 ▸ h2))
                (hxs.2 i h1 h2) (hys.2 i (hlen.1 ▸ h1) (hclen.1 ▸ h2))
                (hzs.2 i (hlen.2 ▸ hlen.1 ▸ h1) (hclen.2 ▸ hclen.1 ▸ h2)))
            fun _ _ hout => env.rel_pure (hD.mkVec_rel hout)
        · simp only [hlen, ↓reduceDIte]; exact hD.fail_rel _ _

private theorem listRel_of_arrRel {α β : Type} {R : α → β → Prop}
    {xs : Array α} {ys : Array β} (h : ArrRel R xs ys) : ListRel R xs.toList ys.toList := by
  have go : ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]) → ListRel R l1 l2 := by
    intro l1; induction l1 with
    | nil => intro l2 hlen _; cases l2 with | nil => trivial | cons _ _ => cases hlen
    | cons _ _ ih =>
      intro l2 hlen hall; cases l2 with
      | nil => cases hlen
      | cons _ _ => exact ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
          ih (Nat.succ.inj hlen) fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
  exact go (by simp [h.1]) (fun i h1 h2 => h.2 i h1 h2)

private theorem list_findSome?_congr {α β γ : Type} {f : α → Option γ} {g : β → Option γ}
    {R : α → β → Prop} (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → xs.findSome? f = ys.findSome? g
  | [], [], _ => rfl
  | x :: _, y :: _, ⟨hxy, htl⟩ => by
    simp only [List.findSome?_cons, hfg x y hxy]
    cases g y with | none => exact list_findSome?_congr hfg htl | some _ => rfl
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem vecLenOf_eq {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    {args : Array V} {cargs : Array Sem.Val} (hargs : ArrRel env.RVal args cargs) :
    vecLenOf D.asVec? args = vecLenOf concreteVecDomain.asVec? cargs := by
  unfold vecLenOf
  rw [← args.toArray_toList, ← cargs.toArray_toList, List.findSome?_toArray, List.findSome?_toArray]
  refine list_findSome?_congr (fun a ca h => ?_) (listRel_of_arrRel hargs)
  cases hv : D.asVec? a with
  | none => rw [hD.asVec_none h hv]; rfl
  | some _ => obtain ⟨_, rfl, hxs⟩ := hD.asVec_some h hv; simp [concreteVecDomain, hxs.1]

private theorem lanesOfArg_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    (broadcast : Bool) (n : Nat) {a : V} {ca : Sem.Val} (ha : env.RVal a ca)
    {col : Array V} (hcol : lanesOfArg D.asVec? broadcast n a = some col) :
    ∃ ccol, lanesOfArg concreteVecDomain.asVec? broadcast n ca = some ccol ∧
      col.size = n ∧ ccol.size = n ∧ ArrRel env.RVal col ccol := by
  unfold lanesOfArg at hcol ⊢
  cases hv : D.asVec? a with
  | none =>
    rw [hv] at hcol; rw [hD.asVec_none ha hv]
    cases broadcast with
    | false => cases hcol
    | true => cases hcol; exact ⟨Array.replicate n ca, rfl, by simp, by simp, arrRel_replicate n ha⟩
  | some xs =>
    rw [hv] at hcol; obtain ⟨cxs, rfl, hxs⟩ := hD.asVec_some ha hv
    simp only [concreteVecDomain]
    by_cases hsz : xs.size = n
    · simp only [hsz, ↓reduceIte, Option.some.injEq] at hcol; subst hcol
      have hcsz : cxs.size = n := hxs.1 ▸ hsz
      simp only [hcsz, ↓reduceIte]; exact ⟨cxs, rfl, hsz, hcsz, hxs⟩
    · simp [hsz] at hcol

private theorem mapM_lanes_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    (broadcast : Bool) (n : Nat) :
    ∀ {xs : List V} {cxs : List Sem.Val} {cols : List (Array V)},
      ListRel env.RVal xs cxs →
      xs.mapM (lanesOfArg D.asVec? broadcast n) = some cols →
      ∃ ccols, cxs.mapM (lanesOfArg concreteVecDomain.asVec? broadcast n) = some ccols ∧
        ListRel (fun col ccol => col.size = n ∧ ccol.size = n ∧ ArrRel env.RVal col ccol) cols ccols
  | [], [], _, _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; exact ⟨[], rfl, trivial⟩
  | a :: _, ca :: _, _, ⟨ha, htl⟩, h => by
    simp only [List.mapM_cons] at h ⊢
    obtain ⟨col, hcol, hrest⟩ := ProofUtil.option_bind_eq_some.mp h
    obtain ⟨cols', hcols', hmk⟩ := ProofUtil.option_bind_eq_some.mp hrest
    cases hmk
    obtain ⟨ccol, hccol, hsz1, hsz2, hrel⟩ := lanesOfArg_rel hD broadcast n ha hcol
    obtain ⟨ccols', hccols', htlRel⟩ := mapM_lanes_rel hD broadcast n htl hcols'
    exact ⟨ccol :: ccols', by simp [hccol, hccols', pure], ⟨⟨hsz1, hsz2, hrel⟩, htlRel⟩⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => False.elim h

private theorem gatherLane_rel {V : Type} [Inhabited V] {R : V → Sem.Val → Prop}
    {cols : Array (Array V)} {ccols : Array (Array Sem.Val)} {n i : Nat} (hi : i < n)
    (hcols : ArrRel (fun c cc => c.size = n ∧ cc.size = n ∧ ArrRel R c cc) cols ccols) :
    ArrRel R (gatherLane cols i) (gatherLane ccols i) := by
  refine ⟨by simp [gatherLane, hcols.1], fun j h1 h2 => ?_⟩
  simp only [gatherLane, Array.size_map] at h1 h2
  simp only [gatherLane, Array.getElem_map]
  obtain ⟨hs1, hs2, hrel⟩ := hcols.2 j h1 h2
  have hi1 : i < cols[j].size := hs1 ▸ hi
  have hi2 : i < ccols[j].size := hs2 ▸ hi
  simp only [Array.getD, hi1, hi2, ↓reduceDIte]; exact hrel.2 i hi1 hi2

theorem liftVecNM_rel {M : Type → Type} [Monad M] {V : Type} [Inhabited V]
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    (broadcast : Bool)
    {f : Array V → M V} {cf : Array Sem.Val → Sem.R Sem.Val}
    (hf : ∀ xs cxs, ArrRel env.RVal xs cxs → env.RM (f xs) env.RVal (cf cxs))
    {args : Array V} {cargs : Array Sem.Val} (hargs : ArrRel env.RVal args cargs) :
    env.RM (liftVecNM D broadcast f args) env.RVal
      (liftVecNM concreteVecDomain broadcast cf cargs) := by
  unfold liftVecNM; rw [vecLenOf_eq hD hargs]
  cases vecLenOf concreteVecDomain.asVec? cargs with
  | none => exact hf args cargs hargs
  | some n =>
    dsimp only
    cases hcols : args.mapM (lanesOfArg D.asVec? broadcast n) with
    | none => exact hD.fail_rel _ _
    | some cols =>
      have hcolsL : args.toList.mapM (lanesOfArg D.asVec? broadcast n) = some cols.toList := by
        rw [Array.mapM_eq_mapM_toList] at hcols
        obtain ⟨l, hl, heq⟩ := Option.map_eq_some_iff.mp hcols; cases heq; simpa using hl
      obtain ⟨ccolsL, hccolsL, hrelL⟩ :=
        mapM_lanes_rel hD broadcast n (listRel_of_arrRel hargs) hcolsL
      rw [show cargs.mapM (lanesOfArg concreteVecDomain.asVec? broadcast n) = some ccolsL.toArray by
        rw [Array.mapM_eq_mapM_toList, hccolsL]; rfl]
      dsimp only
      have hcolsRel : ArrRel (fun c cc => c.size = n ∧ cc.size = n ∧ ArrRel env.RVal c cc)
          cols ccolsL.toArray := by simpa using arrRel_of_listRel hrelL
      exact env.rel_bind
        (mapRangeM_rel env n fun i hi =>
          hf (gatherLane cols i) (gatherLane ccolsL.toArray i) (gatherLane_rel hi hcolsRel))
        fun _ _ hout => env.rel_pure (hD.mkVec_rel hout)

theorem shuffleIndices_bounds {n n2 : Nat} :
    ∀ {mask : List (Option Nat)} {plan : List ShuffleSrc},
      shuffleIndices n mask n2 = some plan →
      ∀ s ∈ plan, match s with | .left i => i < n | .right j => j < n2 | .undef => True
  | [], _, h, _, hs => by
    simp only [shuffleIndices, List.mapM_nil, pure, Option.some.injEq] at h; subst h; cases hs
  | m :: _, _, h, s, hs => by
    simp only [shuffleIndices, List.mapM_cons] at h
    obtain ⟨_, hhd, hrest⟩ := ProofUtil.option_bind_eq_some.mp h
    obtain ⟨_, htl, hmk⟩ := ProofUtil.option_bind_eq_some.mp hrest
    cases hmk
    rcases List.mem_cons.mp hs with rfl | hmem
    · cases m with
      | none => cases hhd; trivial
      | some _ => dsimp only at hhd; split at hhd; · cases hhd; assumption
                  · split at hhd; · cases hhd; omega
                    · cases hhd
    · exact shuffleIndices_bounds htl s hmem

private theorem listRel_eq_refl {α : Type} : ∀ l : List α, ListRel Eq l l
  | [] => trivial | _ :: t => ⟨rfl, listRel_eq_refl t⟩

theorem evalShuffleM_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V}
    {as bs : Array V} {cas cbs : Array Sem.Val}
    (has : ArrRel env.RVal as cas) (hbs : ArrRel env.RVal bs cbs)
    (mask : List (Option Nat))
    {undefLane : M V} {cUndef : Sem.R Sem.Val}
    (hUndef : env.RM undefLane env.RVal cUndef)
    {fail : String → M (Array V)} {cFail : String → Sem.R (Array Sem.Val)}
    (hFail : ∀ msg rc, env.RM (fail msg) (ArrRel env.RVal) rc) :
    env.RM (evalShuffleM as bs mask undefLane fail) (ArrRel env.RVal)
      (evalShuffleM cas cbs mask cUndef cFail) := by
  unfold evalShuffleM; rw [has.1, hbs.1]
  cases shuffleIndices cas.size mask cbs.size with
  | none => exact hFail _ _
  | some plan =>
    dsimp only
    refine env.rel_bind (mapListM_rel env ?_ (listRel_eq_refl plan)) fun _ _ hls =>
      env.rel_pure (arrRel_of_listRel hls)
    intro s1 s2 heq; subst heq
    cases s1 with
    | undef => exact hUndef
    | left i =>
      by_cases hi : i < as.size
      · have hi2 : i < cas.size := has.1 ▸ hi
        simp only [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi2]
        exact env.rel_pure (has.2 i hi hi2)
      · simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hi),
          Array.getElem?_eq_none (Nat.le_of_not_lt (has.1 ▸ hi))]; exact hUndef
    | right j =>
      by_cases hj : j < bs.size
      · have hj2 : j < cbs.size := hbs.1 ▸ hj
        simp only [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj2]
        exact env.rel_pure (hbs.2 j hj hj2)
      · simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hj),
          Array.getElem?_eq_none (Nat.le_of_not_lt (hbs.1 ▸ hj))]; exact hUndef

theorem extractAggAt_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : AggDomain V M} (hD : AggDomainRel env D) :
    ∀ (idx : List Nat) {v : V} {cv : Sem.Val}, env.RVal v cv →
      env.RM (extractAggAt D v idx) env.RVal (Sem.Eval.extractVal cv idx)
  | [], _, _, hv => env.rel_pure hv
  | i :: rest, v, _, hv => by
    unfold extractAggAt
    cases ha : D.asAgg? v with
    | none => exact hD.fail_rel _ _
    | some fs =>
      obtain ⟨cfs, rfl, hfs⟩ := hD.asAgg_some hv ha
      by_cases hi : i < fs.size
      · have hi2 : i < cfs.size := hfs.1 ▸ hi
        simp only [hi, ↓reduceDIte, Sem.Eval.extractVal, hi2]
        exact extractAggAt_rel hD rest (hfs.2 i hi hi2)
      · simp only [hi, ↓reduceDIte]; exact hD.fail_rel _ _

theorem insertAggAt_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : AggDomain V M} (hD : AggDomainRel env D) :
    ∀ (idx : List Nat) {v e : V} {cv ce : Sem.Val}, env.RVal v cv → env.RVal e ce →
      env.RM (insertAggAt D v idx e) env.RVal (Sem.Eval.insertVal cv idx ce)
  | [], _, _, _, _, _, he => env.rel_pure he
  | i :: rest, v, _, _, _, hv, he => by
    unfold insertAggAt
    cases ha : D.asAgg? v with
    | none => exact hD.fail_rel _ _
    | some fs =>
      obtain ⟨cfs, rfl, hfs⟩ := hD.asAgg_some hv ha
      by_cases hi : i < fs.size
      · have hi2 : i < cfs.size := hfs.1 ▸ hi
        simp only [hi, ↓reduceDIte, Sem.Eval.insertVal, hi2]
        exact env.rel_bind (insertAggAt_rel hD rest (hfs.2 i hi hi2) he) fun _ _ hxcx =>
          env.rel_pure (hD.mkAgg_rel (arrRel_set hfs hi hi2 hxcx))
      · simp only [hi, ↓reduceDIte]; exact hD.fail_rel _ _

theorem selectValIdxM_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    {sel : Option Nat → V → V → V → M V}
    {csel : Option Nat → Sem.Val → Sem.Val → Sem.Val → Sem.R Sem.Val}
    (hsel : ∀ k c cc t ct f cf, env.RVal c cc → env.RVal t ct → env.RVal f cf →
      env.RM (sel k c t f) env.RVal (csel k cc ct cf))
    {c t f : V} {cc ct cf : Sem.Val}
    (hc : env.RVal c cc) (ht : env.RVal t ct) (hf : env.RVal f cf) :
    env.RM (selectValIdxM D sel c t f) env.RVal
      (selectValIdxM concreteVecDomain csel cc ct cf) := by
  unfold selectValIdxM
  cases hvc : D.asVec? c with
  | none => rw [hD.asVec_none hc hvc]; exact hsel none c cc t ct f cf hc ht hf
  | some cs =>
    obtain ⟨ccs, rfl, hcs⟩ := hD.asVec_some hc hvc
    cases hvt : D.asVec? t with
    | none => exact hD.fail_rel _ _
    | some ts =>
      cases hvf : D.asVec? f with
      | none => exact hD.fail_rel _ _
      | some fs =>
        obtain ⟨cts, rfl, hts⟩ := hD.asVec_some ht hvt
        obtain ⟨cfs, rfl, hfs⟩ := hD.asVec_some hf hvf
        simp only [concreteVecDomain]
        by_cases hlen : cs.size = ts.size ∧ ts.size = fs.size
        · have hclen : ccs.size = cts.size ∧ cts.size = cfs.size :=
            ⟨by rw [← hcs.1, ← hts.1]; exact hlen.1, by rw [← hts.1, ← hfs.1]; exact hlen.2⟩
          simp only [hlen, hclen, ↓reduceDIte]
          exact env.rel_bind
            (mapRangeM_rel_eq env hcs.1 fun i h1 h2 =>
              hsel (some i) cs[i] ccs[i] (ts[i]'(hlen.1 ▸ h1)) (cts[i]'(hclen.1 ▸ h2))
                (fs[i]'(hlen.2 ▸ hlen.1 ▸ h1)) (cfs[i]'(hclen.2 ▸ hclen.1 ▸ h2))
                (hcs.2 i h1 h2) (hts.2 i (hlen.1 ▸ h1) (hclen.1 ▸ h2))
                (hfs.2 i (hlen.2 ▸ hlen.1 ▸ h1) (hclen.2 ▸ hclen.1 ▸ h2)))
            fun _ _ hout => env.rel_pure (hD.mkVec_rel hout)
        · simp only [hlen, ↓reduceDIte]; exact hD.fail_rel _ _

theorem selectValM_rel {M : Type → Type} [Monad M] {V : Type}
    {env : RelEnv M V} {D : VecDomain V M} (hD : VecDomainRel env D)
    {sel : V → V → V → M V} {csel : Sem.Val → Sem.Val → Sem.Val → Sem.R Sem.Val}
    (hsel : ∀ c cc t ct f cf, env.RVal c cc → env.RVal t ct → env.RVal f cf →
      env.RM (sel c t f) env.RVal (csel cc ct cf))
    {c t f : V} {cc ct cf : Sem.Val}
    (hc : env.RVal c cc) (ht : env.RVal t ct) (hf : env.RVal f cf) :
    env.RM (selectValM D sel c t f) env.RVal
      (selectValM concreteVecDomain csel cc ct cf) :=
  selectValIdxM_rel hD (fun _ => hsel) hc ht hf

/-! ## 6. Multi-Index GEP Simulation Theorems (`GepDomainRel`) -/

structure GepDomainRel {M : Type → Type} [Monad M] {V Idx Off : Type}
    (env : RelEnv M V) (RIdx : Idx → Nat × UInt64 → Prop) (ROff : Off → Int → Prop)
    (D : GepDomain Idx Off M) : Prop where
  zero_rel : env.RM D.zero ROff (.ok 0)
  addConst_rel : ∀ {acc cacc} (off : Nat), ROff acc cacc →
    env.RM (D.addConst acc off) ROff (.ok (cacc + off))
  addScaled_rel : ∀ {acc cacc ix wb} (sz : Nat), ROff acc cacc → RIdx ix wb →
    env.RM (D.addScaled acc ix sz) ROff (.ok (cacc + sextIdx wb.1 wb.2 * sz))

theorem evalGepFromM_rel {M : Type → Type} [Monad M] {V Idx Off : Type}
    {env : RelEnv M V} {RIdx : Idx → Nat × UInt64 → Prop} {ROff : Off → Int → Prop}
    {D : GepDomain Idx Off M} (hD : GepDomainRel env RIdx ROff D)
    {idxAt : Nat → M Idx} {cIdxAt : Nat → Sem.R (Nat × UInt64)}
    (hIdx : ∀ pos, env.RM (idxAt pos) RIdx (cIdxAt pos)) :
    ∀ (steps : List (Nat × GepStep)) {init : Off} {cinit : Int}, ROff init cinit →
      env.RM (evalGepFromM D idxAt init steps) ROff
        (evalGepFromM concreteGepDomain cIdxAt cinit steps)
  | [], _, _, hinit => env.rel_pure hinit
  | (pos, step) :: rest, _, _, hinit => by
    unfold evalGepFromM
    cases step with
    | baseStride sz | seqStride sz =>
      exact env.rel_bind (hIdx pos) fun _ _ hwb =>
        env.rel_bind (hD.addScaled_rel sz hinit hwb) fun _ _ hacc =>
          evalGepFromM_rel hD hIdx rest hacc
    | structField off =>
      exact env.rel_bind (hD.addConst_rel off hinit) fun _ _ hacc =>
        evalGepFromM_rel hD hIdx rest hacc

theorem evalGepM_rel {M : Type → Type} [Monad M] {V Idx Off : Type}
    {env : RelEnv M V} {RIdx : Idx → Nat × UInt64 → Prop} {ROff : Off → Int → Prop}
    {D : GepDomain Idx Off M} (hD : GepDomainRel env RIdx ROff D)
    {idxAt : Nat → M Idx} {cIdxAt : Nat → Sem.R (Nat × UInt64)}
    (hIdx : ∀ pos, env.RM (idxAt pos) RIdx (cIdxAt pos))
    (steps : List (Nat × GepStep)) :
    env.RM (evalGepM D idxAt steps) ROff (evalGepM concreteGepDomain cIdxAt steps) :=
  env.rel_bind hD.zero_rel fun _ _ hz => evalGepFromM_rel hD hIdx steps hz

private theorem liftLayoutR_ok_iff {α : Type} {r : Sem.R α} {a : α} :
    (match r with
     | .ok v => Except.ok v
     | .error (.unsupported msg) => Except.error msg
     | .error f => Except.error (reprStr f)) = .ok a ↔ r = .ok a := by
  cases r with | ok _ => simp | error f => cases f <;> simp

private theorem planGepRest_gepRest (L : Layout) (idxs : List (Nat × UInt64))
    (constIdx : Nat → Option Int)
    (hConst : ∀ pos w b, idxs[pos]? = some (w, b) → constIdx pos = some ((b &&& mask w).toNat : Int))
    (cIdxAt : Nat → Sem.R (Nat × UInt64))
    (hIdxAt : ∀ pos wb, idxs[pos]? = some wb → cIdxAt pos = .ok wb) :
    ∀ (fuel rem : Nat) (curTy : Ty) (pos : Nat) (steps : List (Nat × GepStep)) (finalTy : Ty)
      (init : Int),
      pos + rem = idxs.length →
      planGepRest L fuel rem curTy pos constIdx = .ok (steps, finalTy) →
      ∃ d, L.gepRest fuel curTy (idxs.drop pos) = .ok d ∧
        evalGepFromM concreteGepDomain cIdxAt init steps = .ok (init + d)
  | _, 0, _, pos, _, _, _, hlen, hp => by
    simp only [planGepRest, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨0, by simp [Layout.gepRest, pure, Except.pure], by simp [evalGepFromM, pure, Except.pure]⟩
  | 0, _ + 1, _, _, _, _, _, _, hp => by cases hp
  | fuel + 1, rem + 1, curTy, pos, steps, finalTy, init, hlen, hp => by
    have hpos : pos < idxs.length := by omega
    have hget : idxs[pos]? = some idxs[pos] := List.getElem?_eq_getElem hpos
    rw [List.drop_eq_getElem_cons hpos]
    unfold planGepRest at hp; unfold Layout.gepRest
    cases hres : L.resolve curTy with
    | struct fs packed =>
      rw [hres] at hp; rcases hwb : idxs[pos] with ⟨w, b⟩; rw [hwb] at hget
      rw [hConst pos w b hget] at hp
      simp only [show ¬ (((b &&& mask w).toNat : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast] at hp
      cases hfk : fs[(b &&& mask w).toNat]? with
      | none => rw [hfk] at hp; cases hp
      | some f =>
        rw [hfk] at hp
        obtain ⟨offs, hoffs, hrest⟩ := ProofUtil.except_bind_ok.mp hp
        obtain ⟨⟨restSteps, finalTy'⟩, hplan, hmk⟩ := ProofUtil.except_bind_ok.mp hrest; cases hmk
        have hoffs' : L.fieldOffsets fs packed = .ok offs := liftLayoutR_ok_iff.mp hoffs
        obtain ⟨d, hgep, heval⟩ :=
          planGepRest_gepRest L idxs constIdx hConst cIdxAt hIdxAt fuel rem f (pos + 1)
            restSteps finalTy' (init + offs.getD (b &&& mask w).toNat 0) (by omega) hplan
        refine ⟨(offs.getD (b &&& mask w).toNat 0 : Int) + d,
          by simp only [hfk, hoffs', hgep, bind, Except.bind, pure, Except.pure], ?_⟩
        change evalGepFromM concreteGepDomain cIdxAt (init + offs.getD (b &&& mask w).toNat 0) restSteps = _
        rw [heval, Int.add_assoc]
    | arr _ e =>
      rw [hres] at hp; rcases hwb : idxs[pos] with ⟨w, b⟩; rw [hwb] at hget
      obtain ⟨ie, hie, hrest⟩ := ProofUtil.except_bind_ok.mp hp
      obtain ⟨⟨restSteps, finalTy'⟩, hplan, hmk⟩ := ProofUtil.except_bind_ok.mp hrest; cases hmk
      have hie' : L.info e = .ok ie := liftLayoutR_ok_iff.mp hie
      obtain ⟨d, hgep, heval⟩ :=
        planGepRest_gepRest L idxs constIdx hConst cIdxAt hIdxAt fuel rem e (pos + 1)
          restSteps _ (init + sextIdx w b * ie.alloc) (by omega) hplan
      refine ⟨sextIdx w b * ie.alloc + d,
        by simp only [hie', hgep, bind, Except.bind, pure, Except.pure], ?_⟩
      unfold evalGepFromM; rw [hIdxAt pos (w, b) hget]
      change evalGepFromM concreteGepDomain cIdxAt (init + sextIdx w b * ie.alloc) restSteps = _
      rw [heval, Int.add_assoc]
    | vec _ e =>
      rw [hres] at hp; rcases hwb : idxs[pos] with ⟨w, b⟩; rw [hwb] at hget
      dsimp only at hp; split at hp; · cases hp
      rename_i hne
      obtain ⟨ie, hie, hrest⟩ := ProofUtil.except_bind_ok.mp hp
      obtain ⟨⟨restSteps, finalTy'⟩, hplan, hmk⟩ := ProofUtil.except_bind_ok.mp hrest; cases hmk
      have hie' : L.info e = .ok ie := liftLayoutR_ok_iff.mp hie
      obtain ⟨d, hgep, heval⟩ :=
        planGepRest_gepRest L idxs constIdx hConst cIdxAt hIdxAt fuel rem e (pos + 1)
          restSteps _ (init + sextIdx w b * ie.size) (by omega) hplan
      refine ⟨sextIdx w b * ie.size + d, ?_, ?_⟩
      · dsimp only; split; · exact absurd ‹_› hne
        · simp only [hie', hgep, bind, Except.bind, pure, Except.pure]
      · unfold evalGepFromM; rw [hIdxAt pos (w, b) hget]
        change evalGepFromM concreteGepDomain cIdxAt (init + sextIdx w b * ie.size) restSteps = _
        rw [heval, Int.add_assoc]
    | int _ | float _ | void | label | metadata | ptr _ _ | named _ | func _ _ _ =>
      rw [hres] at hp; cases hp

theorem planGep_gepOffset (L : Layout) (srcTy : Ty) (idxs : List (Nat × UInt64))
    (constIdx : Nat → Option Int)
    (hConst : ∀ pos w b, idxs[pos]? = some (w, b) → constIdx pos = some ((b &&& mask w).toNat : Int))
    (cIdxAt : Nat → Sem.R (Nat × UInt64))
    (hIdxAt : ∀ pos wb, idxs[pos]? = some wb → cIdxAt pos = .ok wb)
    {steps : List (Nat × GepStep)} {finalTy : Ty}
    (hp : planGep L srcTy idxs.length constIdx = .ok (steps, finalTy)) :
    evalGepM concreteGepDomain cIdxAt steps = L.gepOffset srcTy idxs := by
  cases idxs with
  | nil =>
    simp only [List.length_nil, planGep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp [evalGepM, evalGepFromM, concreteGepDomain, Layout.gepOffset, pure, Except.pure, bind, Except.bind]
  | cons hd tl =>
    rcases hd with ⟨w0, b0⟩; simp only [List.length_cons, planGep] at hp
    obtain ⟨i0, hi0, hrest⟩ := ProofUtil.except_bind_ok.mp hp
    obtain ⟨⟨restSteps, finalTy'⟩, hplan, hmk⟩ := ProofUtil.except_bind_ok.mp hrest; cases hmk
    have hi0' : L.info srcTy = .ok i0 := liftLayoutR_ok_iff.mp hi0
    obtain ⟨d, hgep, heval⟩ :=
      planGepRest_gepRest L ((w0, b0) :: tl) constIdx hConst cIdxAt hIdxAt layoutFuel tl.length
        srcTy 1 restSteps finalTy' (0 + sextIdx w0 b0 * i0.alloc) (by simp; omega) hplan
    simp only [List.drop_succ_cons, List.drop_zero] at hgep
    unfold evalGepM evalGepFromM Layout.gepOffset
    simp only [hi0', hgep, bind, Except.bind, pure, Except.pure]
    change (cIdxAt 0 >>= fun ix => concreteGepDomain.addScaled 0 ix i0.alloc >>= fun acc =>
      evalGepFromM concreteGepDomain cIdxAt acc restSteps) = _
    rw [hIdxAt 0 (w0, b0) rfl]
    change evalGepFromM concreteGepDomain cIdxAt (0 + sextIdx w0 b0 * i0.alloc) restSteps = _
    rw [heval, Int.zero_add]

/-! ## 7. Integer Domain Simulation Theorems (`IntDomainRel`) -/

structure IntDomainRel {M : Type → Type} [Monad M] {V : Type}
    (env : RelEnv M V) (D : IntDomain V M) : Prop where
  constInt_rel : ∀ w v, env.RM (D.constInt w v) env.RVal (concreteIntDomain.constInt w v)
  bin_rel : ∀ op w {a b ca cb}, env.RVal a ca → env.RVal b cb →
    env.RM (D.bin op w a b) env.RVal (concreteIntDomain.bin op w ca cb)
  icmp_rel : ∀ p w {a b ca cb}, env.RVal a ca → env.RVal b cb →
    env.RM (D.icmp p w a b) env.RVal (concreteIntDomain.icmp p w ca cb)
  ite_rel : ∀ w {c t f cc ct cf}, env.RVal c cc → env.RVal t ct → env.RVal f cf →
    env.RM (D.ite w c t f) env.RVal (concreteIntDomain.ite w cc ct cf)
  resize_rel : ∀ w1 w2 signed {x cx}, env.RVal x cx →
    env.RM (D.resize w1 w2 signed x) env.RVal (concreteIntDomain.resize w1 w2 signed cx)
  extractBit_rel : ∀ w i {x cx}, env.RVal x cx →
    env.RM (D.extractBit w i x) env.RVal (concreteIntDomain.extractBit w i cx)

section IntRelTheorems
variable {M : Type → Type} [Monad M] {V : Type}
variable {env : RelEnv M V} {D : IntDomain V M}

private abbrev rb := @RelEnv.rel_bind

theorem evalPopcountGo_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val}
    (hx : env.RVal x cx) :
    ∀ (n : Nat) {acc : V} {cacc : Sem.Val}, env.RVal acc cacc →
      env.RM (evalPopcountGo D w x n acc) env.RVal (evalPopcountGo concreteIntDomain w cx n cacc)
  | 0, _, _, hacc => env.rel_pure hacc
  | n + 1, _, _, hacc =>
    rb env (hD.extractBit_rel w n hx) fun _ _ hb =>
    rb env (hD.resize_rel 1 w false hb) fun _ _ hbz =>
    rb env (hD.bin_rel .add w hacc hbz) fun _ _ hacc' =>
    evalPopcountGo_rel hD w hx n hacc'

theorem evalPopcount_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val}
    (hx : env.RVal x cx) :
    env.RM (evalPopcount D w x) env.RVal (evalPopcount concreteIntDomain w cx) := by
  unfold evalPopcount; split; · exact hD.constInt_rel 0 0
  · exact rb env (hD.constInt_rel w 0) fun _ _ hz => evalPopcountGo_rel hD w hx w hz

theorem evalClzGo_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val}
    (hx : env.RVal x cx) :
    ∀ (rem : Nat) {acc : V} {cacc : Sem.Val}, env.RVal acc cacc →
      env.RM (evalClzGo D w x rem acc) env.RVal (evalClzGo concreteIntDomain w cx rem cacc)
  | 0, _, _, hacc => env.rel_pure hacc
  | rem + 1, _, _, hacc =>
    rb env (hD.extractBit_rel w (w - (rem + 1)) hx) fun _ _ hb =>
    rb env (hD.constInt_rel w (w - 1 - (w - (rem + 1)))) fun _ _ hc =>
    rb env (hD.ite_rel w hb hc hacc) fun _ _ hacc' =>
    evalClzGo_rel hD w hx rem hacc'

theorem evalClz_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val}
    (hx : env.RVal x cx) :
    env.RM (evalClz D w x) env.RVal (evalClz concreteIntDomain w cx) := by
  unfold evalClz; split; · exact hD.constInt_rel 0 0
  · exact rb env (hD.constInt_rel w w) fun _ _ hz => evalClzGo_rel hD w hx w hz

theorem evalCtzGo_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val}
    (hx : env.RVal x cx) :
    ∀ (n : Nat) {acc : V} {cacc : Sem.Val}, env.RVal acc cacc →
      env.RM (evalCtzGo D w x n acc) env.RVal (evalCtzGo concreteIntDomain w cx n cacc)
  | 0, _, _, hacc => env.rel_pure hacc
  | n + 1, _, _, hacc =>
    rb env (hD.extractBit_rel w n hx) fun _ _ hb =>
    rb env (hD.constInt_rel w n) fun _ _ hc =>
    rb env (hD.ite_rel w hb hc hacc) fun _ _ hacc' =>
    evalCtzGo_rel hD w hx n hacc'

theorem evalCtz_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val}
    (hx : env.RVal x cx) :
    env.RM (evalCtz D w x) env.RVal (evalCtz concreteIntDomain w cx) := by
  unfold evalCtz; split; · exact hD.constInt_rel 0 0
  · exact rb env (hD.constInt_rel w w) fun _ _ hz => evalCtzGo_rel hD w hx w hz

theorem evalBitReverseGo_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val}
    (hx : env.RVal x cx) :
    ∀ (n : Nat) {acc : V} {cacc : Sem.Val}, env.RVal acc cacc →
      env.RM (evalBitReverseGo D w x n acc) env.RVal
        (evalBitReverseGo concreteIntDomain w cx n cacc)
  | 0, _, _, hacc => env.rel_pure hacc
  | n + 1, _, _, hacc =>
    rb env (hD.extractBit_rel w n hx) fun _ _ hb =>
    rb env (hD.resize_rel 1 w false hb) fun _ _ hbz =>
    rb env (hD.constInt_rel w (w - 1 - n)) fun _ _ hsh =>
    rb env (hD.bin_rel .shl w hbz hsh) fun _ _ hpl =>
    rb env (hD.bin_rel .or w hacc hpl) fun _ _ hacc' =>
    evalBitReverseGo_rel hD w hx n hacc'

theorem evalBitReverse_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val}
    (hx : env.RVal x cx) :
    env.RM (evalBitReverse D w x) env.RVal (evalBitReverse concreteIntDomain w cx) := by
  unfold evalBitReverse; split; · exact env.rel_pure hx
  · exact rb env (hD.constInt_rel w 0) fun _ _ hz => evalBitReverseGo_rel hD w hx w hz

theorem evalMinMax_rel (hD : IntDomainRel env D) (signed isMax : Bool) (w : Nat)
    {a b : V} {ca cb : Sem.Val} (ha : env.RVal a ca) (hb : env.RVal b cb) :
    env.RM (evalMinMax D signed isMax w a b) env.RVal
      (evalMinMax concreteIntDomain signed isMax w ca cb) :=
  rb env (hD.icmp_rel (if signed then .slt else .ult) w ha hb) fun _ _ hlt => by
    cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hD.ite_rel w hlt ha hb
    · exact hD.ite_rel w hlt hb ha

theorem evalAbs_rel (hD : IntDomainRel env D) (w : Nat) {x : V} {cx : Sem.Val} (hx : env.RVal x cx) :
    env.RM (evalAbs D w x) env.RVal (evalAbs concreteIntDomain w cx) :=
  rb env (hD.constInt_rel w 0) fun _ _ hz =>
  rb env (hD.icmp_rel .slt w hx hz) fun _ _ hneg =>
  rb env (hD.bin_rel .sub w hz hx) fun _ _ hnx =>
  hD.ite_rel w hneg hnx hx

theorem evalAbsDiff_rel (hD : IntDomainRel env D) (signed : Bool) (w : Nat)
    {a b : V} {ca cb : Sem.Val} (ha : env.RVal a ca) (hb : env.RVal b cb) :
    env.RM (evalAbsDiff D signed w a b) env.RVal
      (evalAbsDiff concreteIntDomain signed w ca cb) :=
  rb env (hD.icmp_rel (if signed then .slt else .ult) w ha hb) fun _ _ hlt =>
  rb env (hD.bin_rel .sub w hb ha) fun _ _ hd1 =>
  rb env (hD.bin_rel .sub w ha hb) fun _ _ hd2 =>
  hD.ite_rel w hlt hd1 hd2

theorem evalClamp_rel (hD : IntDomainRel env D) (signed : Bool) (w : Nat)
    {x lo hi : V} {cx clo chi : Sem.Val}
    (hx : env.RVal x cx) (hlo : env.RVal lo clo) (hhi : env.RVal hi chi) :
    env.RM (evalClamp D signed w x lo hi) env.RVal
      (evalClamp concreteIntDomain signed w cx clo chi) :=
  rb env (evalMinMax_rel hD signed true w hx hlo) fun _ _ hm =>
  evalMinMax_rel hD signed false w hm hhi

theorem evalMinMax3_rel (hD : IntDomainRel env D) (signed isMax : Bool) (w : Nat)
    {a b c : V} {ca cb cc : Sem.Val}
    (ha : env.RVal a ca) (hb : env.RVal b cb) (hc : env.RVal c cc) :
    env.RM (evalMinMax3 D signed isMax w a b c) env.RVal
      (evalMinMax3 concreteIntDomain signed isMax w ca cb cc) :=
  rb env (evalMinMax_rel hD signed isMax w ha hb) fun _ _ hm =>
  evalMinMax_rel hD signed isMax w hm hc

theorem evalMedian3_rel (hD : IntDomainRel env D) (signed : Bool) (w : Nat)
    {a b c : V} {ca cb cc : Sem.Val}
    (ha : env.RVal a ca) (hb : env.RVal b cb) (hc : env.RVal c cc) :
    env.RM (evalMedian3 D signed w a b c) env.RVal
      (evalMedian3 concreteIntDomain signed w ca cb cc) :=
  rb env (evalMinMax_rel hD signed false w ha hb) fun _ _ hmn =>
  rb env (evalMinMax_rel hD signed true w ha hb) fun _ _ hmx =>
  rb env (evalMinMax_rel hD signed false w hmx hc) fun _ _ hm2 =>
  evalMinMax_rel hD signed true w hmn hm2

theorem evalClampToWidth_rel (hD : IntDomainRel env D) (vw w2 : Nat) (dstSigned : Bool)
    {v : V} {cv : Sem.Val} (hv : env.RVal v cv) :
    env.RM (evalClampToWidth D vw w2 dstSigned v) env.RVal
      (evalClampToWidth concreteIntDomain vw w2 dstSigned cv) :=
  rb env (hD.constInt_rel vw _) fun _ _ hloC =>
  rb env (hD.constInt_rel vw _) fun _ _ hhiC =>
  rb env (hD.icmp_rel .slt vw hv hloC) fun _ _ hltLo =>
  rb env (hD.ite_rel vw hltLo hloC hv) fun _ _ hc1 =>
  rb env (hD.icmp_rel .slt vw hhiC hc1) fun _ _ hgtHi =>
  rb env (hD.ite_rel vw hgtHi hhiC hc1) fun _ _ hc2 =>
  hD.resize_rel vw w2 false hc2

theorem evalHadd_rel (hD : IntDomainRel env D) (signed round : Bool) (w : Nat)
    {a b : V} {ca cb : Sem.Val} (ha : env.RVal a ca) (hb : env.RVal b cb) :
    env.RM (evalHadd D signed round w a b) env.RVal
      (evalHadd concreteIntDomain signed round w ca cb) := by
  unfold evalHadd
  refine rb env (hD.resize_rel w (w + 1) signed ha) fun _ _ hae =>
    rb env (hD.resize_rel w (w + 1) signed hb) fun _ _ hbe =>
    rb env (hD.bin_rel .add (w + 1) hae hbe) fun _ _ hs0 => ?_
  have tail : ∀ {s1 cs1}, env.RVal s1 cs1 →
      env.RM (do let one ← D.constInt (w + 1) 1
                 let sh ← D.bin (if signed then .ashr else .lshr) (w + 1) s1 one
                 D.resize (w + 1) w false sh)
        env.RVal
        (do let one ← concreteIntDomain.constInt (w + 1) 1
            let sh ← concreteIntDomain.bin (if signed then .ashr else .lshr) (w + 1) cs1 one
            concreteIntDomain.resize (w + 1) w false sh) := fun hs1 =>
    rb env (hD.constInt_rel (w + 1) 1) fun _ _ hone =>
    rb env (hD.bin_rel (if signed then .ashr else .lshr) (w + 1) hs1 hone) fun _ _ hsh =>
    hD.resize_rel (w + 1) w false hsh
  cases round with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact rb env (env.rel_pure hs0) fun _ _ h => tail h
  | true =>
    simp only [↓reduceIte]
    exact rb env (hD.constInt_rel (w + 1) 1) fun _ _ hone =>
      rb env (hD.bin_rel .add (w + 1) hs0 hone) fun _ _ h => tail h

theorem evalSatAddSub_rel (hD : IntDomainRel env D) (signed isSub : Bool) (w : Nat)
    {a b : V} {ca cb : Sem.Val} (ha : env.RVal a ca) (hb : env.RVal b cb) :
    env.RM (evalSatAddSub D signed isSub w a b) env.RVal
      (evalSatAddSub concreteIntDomain signed isSub w ca cb) := by
  unfold evalSatAddSub
  cases signed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases isSub <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact rb env (hD.bin_rel .add w ha hb) fun _ _ hr =>
        rb env (hD.icmp_rel .ult w hr ha) fun _ _ hov =>
        rb env (hD.constInt_rel w (2 ^ w - 1)) fun _ _ hhi => hD.ite_rel w hov hhi hr
    · exact rb env (hD.icmp_rel .ult w ha hb) fun _ _ huf =>
        rb env (hD.bin_rel .sub w ha hb) fun _ _ hr =>
        rb env (hD.constInt_rel w 0) fun _ _ hz => hD.ite_rel w huf hz hr
  · exact rb env (hD.resize_rel w (w + 1) true ha) fun _ _ hae =>
      rb env (hD.resize_rel w (w + 1) true hb) fun _ _ hbe =>
      rb env (hD.bin_rel (if isSub then .sub else .add) (w + 1) hae hbe) fun _ _ hr =>
      evalClampToWidth_rel hD (w + 1) w true hr

theorem evalMulHi_rel (hD : IntDomainRel env D) (signed : Bool) (w : Nat)
    {a b : V} {ca cb : Sem.Val} (ha : env.RVal a ca) (hb : env.RVal b cb) :
    env.RM (evalMulHi D signed w a b) env.RVal
      (evalMulHi concreteIntDomain signed w ca cb) :=
  rb env (hD.resize_rel w (2 * w) signed ha) fun _ _ hae =>
  rb env (hD.resize_rel w (2 * w) signed hb) fun _ _ hbe =>
  rb env (hD.bin_rel .mul (2 * w) hae hbe) fun _ _ hpr =>
  rb env (hD.constInt_rel (2 * w) w) fun _ _ hsh =>
  rb env (hD.bin_rel .lshr (2 * w) hpr hsh) fun _ _ hhi =>
  hD.resize_rel (2 * w) w false hhi

theorem evalFunnelShift_rel (hD : IntDomainRel env D) (isRight : Bool) (w : Nat)
    {x y z : V} {cx cy cz : Sem.Val}
    (hx : env.RVal x cx) (hy : env.RVal y cy) (hz : env.RVal z cz) :
    env.RM (evalFunnelShift D isRight w x y z) env.RVal
      (evalFunnelShift concreteIntDomain isRight w cx cy cz) :=
  rb env (hD.constInt_rel w w) fun _ _ hwC =>
  rb env (hD.constInt_rel w 0) fun _ _ hzero =>
  rb env (hD.bin_rel .urem w hz hwC) fun _ _ hs =>
  rb env (hD.bin_rel .sub w hwC hs) fun _ _ hinv =>
  rb env (hD.icmp_rel .eq w hs hzero) fun _ _ hiz =>
  rb env (hD.ite_rel w hiz hzero hinv) fun _ _ hsi => by
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact rb env (hD.bin_rel .shl w hx hs) fun _ _ hhi =>
        rb env (hD.bin_rel .lshr w hy hsi) fun _ _ hlo =>
        rb env (hD.bin_rel .or w hhi hlo) fun _ _ hcomb => hD.ite_rel w hiz hx hcomb
    · exact rb env (hD.bin_rel .shl w hx hsi) fun _ _ hhi =>
        rb env (hD.bin_rel .lshr w hy hs) fun _ _ hlo =>
        rb env (hD.bin_rel .or w hhi hlo) fun _ _ hcomb => hD.ite_rel w hiz hy hcomb

theorem evalRotate_rel (hD : IntDomainRel env D) (w : Nat)
    {x y : V} {cx cy : Sem.Val} (hx : env.RVal x cx) (hy : env.RVal y cy) :
    env.RM (evalRotate D w x y) env.RVal (evalRotate concreteIntDomain w cx cy) :=
  evalFunnelShift_rel hD false w hx hx hy

theorem evalIntConvert_rel (hD : IntDomainRel env D) (w1 w2 : Nat)
    (srcSigned dstSigned sat : Bool) {x : V} {cx : Sem.Val} (hx : env.RVal x cx) :
    env.RM (evalIntConvert D w1 w2 srcSigned dstSigned sat x) env.RVal
      (evalIntConvert concreteIntDomain w1 w2 srcSigned dstSigned sat cx) := by
  unfold evalIntConvert
  cases sat <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact hD.resize_rel w1 w2 srcSigned hx
  · exact rb env (hD.resize_rel w1 (max w1 w2 + 1) srcSigned hx) fun _ _ hxv =>
      evalClampToWidth_rel hD (max w1 w2 + 1) w2 dstSigned hxv

end IntRelTheorems

/-! ## 8. CFG / Phi / Switch Simulation Theorems (`CfgDomainRel`) -/

theorem writeMoves_rel {V : Type} {R : V → Sem.Val → Prop} :
    ∀ {vs : List (Nat × V)} {cvs : List (Nat × Sem.Val)}
      {regs : Array V} {cregs : Array Sem.Val},
      ArrRel R regs cregs → ListRel (fun p q => p.1 = q.1 ∧ R p.2 q.2) vs cvs →
      ArrRel R (writeMoves regs vs) (writeMoves cregs cvs)
  | [], [], _, _, hregs, _ => hregs
  | (d, _) :: _, (_, _) :: _, _, _, hregs, ⟨⟨hd, hv⟩, htl⟩ => by
    subst hd; simp only [writeMoves, List.foldl_cons]
    exact writeMoves_rel (arrRel_setIfInBounds hregs d hv) htl
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => False.elim h

theorem applyMoves_rel {V S : Type} {R : V → Sem.Val → Prop}
    {fetch : Array V → S → V} {cfetch : Array Sem.Val → S → Sem.Val}
    {regs : Array V} {cregs : Array Sem.Val}
    (hregs : ArrRel R regs cregs) (hfetch : ∀ s, R (fetch regs s) (cfetch cregs s))
    (ms : List (Nat × S)) :
    ArrRel R (applyMoves fetch regs ms) (applyMoves cfetch cregs ms) := by
  refine writeMoves_rel hregs ?_
  induction ms with | nil => trivial | cons m _ ih => exact ⟨⟨rfl, hfetch m.2⟩, ih⟩

theorem applyMovesM_rel {M : Type → Type} [Monad M] {V S : Type}
    {env : RelEnv M V}
    {fetch : Array V → S → M V} {cfetch : Array Sem.Val → S → Sem.R Sem.Val}
    {regs : Array V} {cregs : Array Sem.Val}
    (hregs : ArrRel env.RVal regs cregs)
    (hfetch : ∀ s, env.RM (fetch regs s) env.RVal (cfetch cregs s))
    (ms : List (Nat × S)) :
    env.RM (applyMovesM fetch regs ms) (ArrRel env.RVal) (applyMovesM cfetch cregs ms) := by
  refine env.rel_bind (mapListM_rel env (fun p q heq => by
      subst heq; exact env.rel_bind (hfetch p.2) fun _ _ hv => env.rel_pure ⟨rfl, hv⟩)
    (listRel_eq_refl ms)) fun _ _ hvs => env.rel_pure (writeMoves_rel hregs hvs)

structure CfgDomainRel {M : Type → Type} [Monad M] {V C R R' : Type}
    (env : RelEnv M V) (RC : C → Bool → Prop) (RR : R → R' → Prop)
    (D : CfgDomain V C R M) (cMatch : Sem.Val → Int → Bool) : Prop where
  matchCase_rel : ∀ {scrut cscrut} (k : Int), env.RVal scrut cscrut →
    env.RM (D.matchCase scrut k)
      (fun sm b => match sm with | .yes => b = true | .no => b = false | .sym cond => RC cond b)
      (.ok (cMatch cscrut k))
  branch_rel : ∀ {cond b t ct f cf}, RC cond b → RR t ct → RR f cf →
    env.RM (D.branch cond t f) RR (.ok (if b then ct else cf))

def switchSelect {α : Type} (cMatch : Sem.Val → Int → Bool) (cscrut : Sem.Val) (dflt : α) :
    List (Int × α) → α
  | [] => dflt
  | (k, tgt) :: rest => if cMatch cscrut k then tgt else switchSelect cMatch cscrut dflt rest

theorem concrete_evalSwitchChainM_eq {α R' : Type} (cMatch : Sem.Val → Int → Bool)
    (cOnTarget : α → R') (cscrut : Sem.Val) (dflt : α) :
    ∀ (cases : List (Int × α)),
      evalSwitchChainM (concreteCfgDomain cMatch) (fun a => pure (cOnTarget a)) cscrut dflt cases =
        .ok (cOnTarget (switchSelect cMatch cscrut dflt cases))
  | [] => rfl
  | (k, _) :: rest => by
    unfold evalSwitchChainM switchSelect
    cases hc : cMatch cscrut k with
    | true => simp [concreteCfgDomain, hc, pure, Except.pure, bind, Except.bind]
    | false =>
      simp only [concreteCfgDomain, hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      exact concrete_evalSwitchChainM_eq cMatch cOnTarget cscrut dflt rest

theorem evalSwitchChainM_rel {M : Type → Type} [Monad M] {V C α R R' : Type}
    {env : RelEnv M V} {RC : C → Bool → Prop} {RR : R → R' → Prop}
    {D : CfgDomain V C R M} {cMatch : Sem.Val → Int → Bool}
    (hD : CfgDomainRel env RC RR D cMatch)
    {onTarget : α → M R} {cOnTarget : α → R'}
    (hTgt : ∀ a, env.RM (onTarget a) RR (.ok (cOnTarget a)))
    {scrut : V} {cscrut : Sem.Val} (hScrut : env.RVal scrut cscrut)
    (dflt : α) :
    ∀ (cases : List (Int × α)),
      env.RM (evalSwitchChainM D onTarget scrut dflt cases) RR
        (.ok (cOnTarget (switchSelect cMatch cscrut dflt cases)))
  | [] => hTgt dflt
  | (k, tgt) :: rest => by
    unfold evalSwitchChainM switchSelect
    refine env.rel_bind (rc := .ok (cMatch cscrut k))
      (g := fun b => .ok (cOnTarget (if b then tgt else switchSelect cMatch cscrut dflt rest)))
      (hD.matchCase_rel k hScrut) fun sm b hsm => ?_
    cases sm with
    | yes => subst hsm; simp only [↓reduceIte]; exact hTgt tgt
    | no => subst hsm; simp only [Bool.false_eq_true, ↓reduceIte]; exact evalSwitchChainM_rel hD hTgt hScrut dflt rest
    | sym _ =>
      have hbr := env.rel_bind (hTgt tgt) fun _ _ ht =>
        env.rel_bind (evalSwitchChainM_rel hD hTgt hScrut dflt rest) fun _ _ hf =>
          hD.branch_rel hsm ht hf
      rwa [show ((.ok (cOnTarget tgt) : Sem.R R') >>= fun ct =>
          (.ok (cOnTarget (switchSelect cMatch cscrut dflt rest)) : Sem.R R') >>= fun cf =>
            .ok (if b then ct else cf)) =
          .ok (cOnTarget (if b then tgt else switchSelect cMatch cscrut dflt rest)) by cases b <;> rfl] at hbr

/-! ## 9. Concrete `concreteIntDomain` Sanity Theorems Matching `Sem.Int` -/

private theorem concreteInt_const {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (v : Nat) :
    concreteIntDomain.constInt w v = .ok (.int w (UInt64.ofNat v &&& mask w)) := by
  simp [concreteIntDomain, h0, hw, pure, Except.pure]

private theorem concreteInt_icmp {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (p : ICmp) (x y : UInt64) :
    concreteIntDomain.icmp p w (.int w x) (.int w y) =
      .ok (.int 1 (if Sem.Int.icmp p w x y then 1 else 0)) := by
  simp [concreteIntDomain, Sem.Int.V.ofBool, h0, hw, pure, Except.pure]

private theorem concreteInt_ite (w : Nat) (b : Bool) (t f : Sem.Val) :
    concreteIntDomain.ite w (.int 1 (if b then 1 else 0)) t f = .ok (if b then t else f) := by
  cases b <;> rfl

private theorem max_toNat_lt {w : Nat} (signed : Bool) {x y : UInt64}
    (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w) : (Sem.Int.max signed w x y).toNat < 2 ^ w := by
  unfold Sem.Int.max Sem.Int.smax Sem.Int.umax
  cases signed <;> (simp only [Bool.false_eq_true, ↓reduceIte]; split <;> assumption)

private theorem min_toNat_lt {w : Nat} (signed : Bool) {x y : UInt64}
    (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w) : (Sem.Int.min signed w x y).toNat < 2 ^ w := by
  unfold Sem.Int.min Sem.Int.smin Sem.Int.umin
  cases signed <;> (simp only [Bool.false_eq_true, ↓reduceIte]; split <;> assumption)

theorem concrete_evalMinMax_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64)
    (signed isMax : Bool) {x y : UInt64}
    (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w) :
    evalMinMax concreteIntDomain signed isMax w (.int w x) (.int w y) =
      .ok (.int w (if isMax then Sem.Int.max signed w x y else Sem.Int.min signed w x y)) := by
  unfold evalMinMax; dsimp only; rw [concreteInt_icmp h0 hw]; simp only [bind, Except.bind]
  cases isMax <;> cases signed <;>
    simp only [Bool.false_eq_true, ↓reduceIte, concreteInt_ite, Sem.Int.icmp,
      Sem.Int.max, Sem.Int.min, Sem.Int.umax, Sem.Int.umin, Sem.Int.smax, Sem.Int.smin]
  · by_cases hlt : x < y
    · simp [hlt, UInt64.le_of_lt hlt]
    · by_cases heq : x = y
      · subst heq; simp [hlt]
      · simp [hlt, show ¬ x ≤ y from fun h => hlt (UInt64.lt_iff_le_and_ne.mpr ⟨h, heq⟩)]
  · have hxe : Sem.Int.u64 (BitVec.ofNat w x.toNat) = x := UInt64.toNat_inj.mp <| by
      rw [Sem.Int.rel_u64 hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    have hye : Sem.Int.u64 (BitVec.ofNat w y.toNat) = y := UInt64.toNat_inj.mp <| by
      rw [Sem.Int.rel_u64 hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
    rw [← hxe, ← hye]
    have hslt1 := Sem.Int.icmp_eq h0 hw .slt (BitVec.ofNat w x.toNat) (BitVec.ofNat w y.toNat)
    have hslt2 := Sem.Int.icmp_eq h0 hw .slt (BitVec.ofNat w y.toNat) (BitVec.ofNat w x.toNat)
    simp only [Sem.Int.icmp, Sem.IntSpec.icmp] at hslt1 hslt2; rw [hslt1, hslt2]
    cases h1 : (BitVec.ofNat w x.toNat).slt (BitVec.ofNat w y.toNat)
    · cases h2 : (BitVec.ofNat w y.toNat).slt (BitVec.ofNat w x.toNat)
      · have heqBV : BitVec.ofNat w x.toNat = BitVec.ofNat w y.toNat := BitVec.eq_of_toInt_eq <| by
          have h1' : ¬ (BitVec.ofNat w x.toNat).toInt < (BitVec.ofNat w y.toNat).toInt := fun hlt => by
            have := BitVec.slt_iff_toInt_lt.mpr hlt; rw [h1] at this; cases this
          have h2' : ¬ (BitVec.ofNat w y.toNat).toInt < (BitVec.ofNat w x.toNat).toInt := fun hlt => by
            have := BitVec.slt_iff_toInt_lt.mpr hlt; rw [h2] at this; cases this
          omega
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, heqBV]
      · rfl
    · have h1' := BitVec.slt_iff_toInt_lt.mp h1
      have h2 : (BitVec.ofNat w y.toNat).slt (BitVec.ofNat w x.toNat) = false :=
        Bool.eq_false_iff.mpr fun h => by have := BitVec.slt_iff_toInt_lt.mp h; omega
      rw [h2]; rfl
  · by_cases hlt : x < y
    · simp [hlt, show ¬ y ≤ x from fun h => UInt64.not_lt.mpr h hlt]
    · simp [hlt, UInt64.not_lt.mp hlt]
  · cases Sem.Int.slt w x y <;> simp

theorem concrete_evalAbs_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {x : UInt64}
    (hx : x.toNat < 2 ^ w) :
    evalAbs concreteIntDomain w (.int w x) = .ok (.int w (Sem.Int.absE w x)) := by
  unfold evalAbs; rw [concreteInt_const h0 hw 0, show (UInt64.ofNat 0 &&& mask w) = 0 by simp]
  simp only [bind, Except.bind]; rw [concreteInt_icmp h0 hw]
  simp only [bind, Except.bind]
  rw [show concreteIntDomain.bin .sub w (.int w 0) (.int w x) = .ok (.int w (Sem.Int.negE w x)) by
    simp [concreteIntDomain, h0, hw, Sem.Int.V.binS, Sem.Int.sub, Sem.Int.subE, Sem.Int.negE, Sem.Int.ok]]
  simp only [bind, Except.bind, concreteInt_ite]
  have hslt : Sem.Int.icmp .slt w x 0 = Sem.Int.msb w x := by
    simp only [Sem.Int.icmp, Sem.Int.slt]
    have hmsb0 : Sem.Int.msb w 0 = false := by
      unfold Sem.Int.msb; rw [decide_eq_false_iff_not, UInt64.le_iff_toNat_le, Sem.Int.toNat_top h0 hw]
      have := Nat.one_le_two_pow (n := w - 1); simp only [UInt64.toNat_zero]; omega
    rw [hmsb0, show decide (x < 0) = false by simp [UInt64.lt_iff_toNat_lt]]
    cases Sem.Int.msb w x <;> rfl
  rw [hslt]; unfold Sem.Int.absE; cases Sem.Int.msb w x <;> rfl

theorem concrete_evalClamp_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (signed : Bool)
    {x lo hi : UInt64} (hx : x.toNat < 2 ^ w) (hlo : lo.toNat < 2 ^ w) (hhi : hi.toNat < 2 ^ w) :
    evalClamp concreteIntDomain signed w (.int w x) (.int w lo) (.int w hi) =
      .ok (.int w (Sem.Int.clamp signed w x lo hi)) := by
  unfold evalClamp Sem.Int.clamp
  rw [concrete_evalMinMax_eq h0 hw signed true hx hlo]; simp only [bind, Except.bind, ↓reduceIte]
  rw [concrete_evalMinMax_eq h0 hw signed false (max_toNat_lt signed hx hlo) hhi]; simp

theorem concrete_evalMinMax3_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (signed isMax : Bool)
    {x y z : UInt64} (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w) (hz : z.toNat < 2 ^ w) :
    evalMinMax3 concreteIntDomain signed isMax w (.int w x) (.int w y) (.int w z) =
      .ok (.int w (if isMax then Sem.Int.max3 signed w x y z else Sem.Int.min3 signed w x y z)) := by
  unfold evalMinMax3 Sem.Int.max3 Sem.Int.min3
  rw [concrete_evalMinMax_eq h0 hw signed isMax hx hy]; simp only [bind, Except.bind]
  have hm : (if isMax then Sem.Int.max signed w x y else Sem.Int.min signed w x y).toNat < 2 ^ w := by
    cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact min_toNat_lt signed hx hy
    · exact max_toNat_lt signed hx hy
  rw [concrete_evalMinMax_eq h0 hw signed isMax hm hz]; cases isMax <;> rfl

theorem concrete_evalMedian3_eq {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (signed : Bool)
    {x y z : UInt64} (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w) (hz : z.toNat < 2 ^ w) :
    evalMedian3 concreteIntDomain signed w (.int w x) (.int w y) (.int w z) =
      .ok (.int w (Sem.Int.median3 signed w x y z)) := by
  unfold evalMedian3 Sem.Int.median3
  have hmn := min_toNat_lt signed hx hy
  have hmx := max_toNat_lt signed hx hy
  rw [concrete_evalMinMax_eq h0 hw signed false hx hy]; simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
  rw [concrete_evalMinMax_eq h0 hw signed true hx hy]; simp only [bind, Except.bind, ↓reduceIte]
  rw [concrete_evalMinMax_eq h0 hw signed false hmx hz]; simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
  rw [concrete_evalMinMax_eq h0 hw signed true hmn (min_toNat_lt signed hmx hz)]; simp

theorem concrete_evalIntConvert_nonsat_eq {w1 w2 : Nat}
    (h10 : 0 < w1) (h1w : w1 ≤ 64) (h20 : 0 < w2) (h2w : w2 ≤ 64)
    (srcSigned dstSigned : Bool) (x : UInt64) :
    evalIntConvert concreteIntDomain w1 w2 srcSigned dstSigned false (.int w1 x) =
      .ok (.int w2 (if w1 = w2 then x else if w1 < w2 then
        if srcSigned then Sem.Int.sext w1 w2 x else x else Sem.Int.trunc w2 x)) := by
  unfold evalIntConvert concreteIntDomain; simp only [Bool.not_false, ↓reduceIte]
  by_cases heq : w1 = w2
  · subst heq; simp [h10, h1w, pure, Except.pure]
  · simp only [beq_iff_eq, heq, ↓reduceIte]
    by_cases hlt : w1 < w2
    · simp only [hlt, ↓reduceIte, Sem.Concrete.icast, Sem.Concrete.okW, beq_self_eq_true,
        Bool.true_and, decide_eq_true_eq, h10, h1w, h20, h2w, Bool.and_self, pure, Except.pure]
      cases srcSigned <;> simp [hlt]
    · simp only [hlt, ↓reduceIte, Sem.Concrete.icast, Sem.Concrete.okW, beq_self_eq_true,
        Bool.true_and, decide_eq_true_eq, h10, h1w, h20, h2w, Bool.and_self,
        show w2 < w1 by omega, pure, Except.pure]

end AIRLean.IR.EvalDomain
