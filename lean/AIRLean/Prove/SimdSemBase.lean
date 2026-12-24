import AIRLean.Prove.Simd
import AIRLean.Prove.ExecSem
import AIRLean.Prove.RunSemVal

/-!
# Soundness of symbolic SIMD-group collectives (`Simd.lean`)

Proves `symCombine_ok`: whenever `symCombine c act` succeeds with `outs` and obligations holding
under `V`, `Sem.Group.collAll c actC` succeeds with `outsC` where every active lane `l` has
`outsC[l]!.inactive = false`, `outsC[l]!.approx = false`, and `SVOK V outs[l]! outsC[l]!.val`.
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

def mmaOpndC (actC : Array (Option (Array Val))) (l i : Nat) : R Val :=
  match actC[l]? with
  | some (some a) => match a[i]? with
    | some v => pure v
    | none => throw (.unsupported "simdgroup_matrix multiply_accumulate operands")
  | _ => throw (.unsupported "operand of an inactive lane")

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

/-! ## `SM` run lemmas & `Range.forIn` helpers -/

section SMRun
variable {α β : Type}

theorem sm_bind_ok {m : SM α} {f : α → SM β} {s s'' : SS} {b : β}
    (h : (m >>= f).run s = .ok (b, s'')) :
    ∃ a s', m.run s = .ok (a, s') ∧ (f a).run s' = .ok (b, s'') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    exact ⟨r.1, r.2, hr, h⟩

theorem sm_pure_ok {a b : α} {s s' : SS} (h : (pure a : SM α).run s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem sm_throw_ok {e : String} {b : α} {s s' : SS}
    (h : (throw e : SM α).run s = .ok (b, s')) : False := by
  simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, liftM, monadLift,
    MonadLift.monadLift, bind, Except.bind, Except.error] at h
  cases h

theorem sm_unsup_ok {e : String} {b : α} {s s' : SS}
    (h : (unsup e : SM α).run s = .ok (b, s')) : False := sm_throw_ok h

theorem sm_liftD_ok {f : Dag → Dag × Arg} {a : Arg} {s s' : SS}
    (h : (liftD f).run s = .ok (a, s')) :
    f s.dag = (s'.dag, a) ∧ s'.obls = s.obls := by
  simp only [liftD, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem sm_modify_push_ok {a : Arg} {why : String} {u : Unit} {s s' : SS}
    (h : (modify (fun s : SS => { s with obls := s.obls.push (a, why) }) : SM Unit).run s = .ok (u, s')) :
    SLe s s' ∧ ∀ e, Good e s' → holds e.V a := by
  simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨⟨Dag.Sub.refl _, fun x hx => ?_⟩, fun e hg => hg.2 (a, why) ?_⟩
  · exact Array.mem_push.mpr (.inl hx)
  · exact Array.mem_push.mpr (.inr rfl)

theorem sm_oblige_ok {a : Arg} {why : String} {u : Unit} {s s' : SS}
    (h : (oblige a why).run s = .ok (u, s')) :
    SLe s s' ∧ ∀ e, Good e s' → holds e.V a := by
  unfold oblige at h
  cases a with
  | imm v =>
    cases v with
    | zero => exact sm_modify_push_ok h
    | succ v' =>
      cases v' with
      | zero =>
        obtain ⟨-, rfl⟩ := sm_pure_ok h
        exact ⟨SLe.refl _, fun e _ => by simp [holds, Arg.val]⟩
      | succ _ => exact sm_modify_push_ok h
  | node _ => exact sm_modify_push_ok h

theorem sm_or1_ok {a b r : Arg} {s s' : SS}
    (h : (liftD (·.or1 a b)).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ holds e.V a ∨ holds e.V b) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h
  obtain ⟨hs, hv⟩ := or1_val hf
  exact ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_imp_ok {a b r : Arg} {s s' : SS}
    (h : (liftD (·.imp a b)).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ (holds e.V a → holds e.V b)) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h
  obtain ⟨hs, hv⟩ := imp_val hf
  exact ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

theorem sm_mapM_ok {γ : Type} {f : γ → SM β}
    {l : List γ} {s : SS} {r : List β} {s' : SS}
    (h : (l.mapM f).run s = .ok (r, s'))
    (P : γ → β → SS → Prop)
    (hmono : ∀ x b s s', P x b s → SLe s s' → P x b s')
    (hf : ∀ x ∈ l, ∀ s0 b s1, SLe s s0 → (f x).run s0 = .ok (b, s1) → SLe s0 s1 ∧ P x b s1) :
    SLe s s' ∧ r.length = l.length ∧
    ∀ i (h1 : i < r.length) (h2 : i < l.length), P l[i] r[i] s' := by
  induction l generalizing s r s' with
  | nil =>
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | cons x l ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b1, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨bs, s2, h3, h4⟩ := sm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
    obtain ⟨le1, p1⟩ := hf x (.head _) s b1 s1 (SLe.refl _) h1
    obtain ⟨le2, hl, p2⟩ := ih h3
      (fun y hy s0 b s' hle => hf y (.tail _ hy) s0 b s' (le1.trans hle))
    refine ⟨le1.trans le2, by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact hmono _ _ _ _ p1 le2
    | succ i => exact p2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem sm_foldlM_ok {γ : Type} {f : β → γ → SM β} (l0 : List γ) (P : List γ → β → SS → Prop)
    (hf : ∀ xs x rest b s b' s', xs ++ x :: rest = l0 → P xs b s → (f b x).run s = .ok (b', s') →
      SLe s s' ∧ P (xs ++ [x]) b' s') :
    ∀ (l xs : List γ) (b : β) (s : SS) (r : β) (s' : SS), xs ++ l = l0 → P xs b s →
      (l.foldlM f b).run s = .ok (r, s') → SLe s s' ∧ P (xs ++ l) r s'
  | [], xs, b, s, r, s', _, hp, h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, by simpa using hp⟩
  | x :: l, xs, b, s, r, s', hl, hp, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨b1, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨le1, p1⟩ := hf xs x l b s b1 s1 hl hp h1
    obtain ⟨le2, p2⟩ := sm_foldlM_ok l0 P hf l (xs ++ [x]) b1 s1 r s' (by simpa using hl) p1 h2
    exact ⟨le1.trans le2, by simpa using p2⟩

end SMRun

theorem u64_eq_ofNat_toNat {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    UInt64.ofNat x.toNat = Int.u64 x := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat hw, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hw))]


theorem r_bind_ok {α β : Type} {a : α} {f : α → R β} :
    ((.ok a : R α) >>= f) = f a := rfl


end AIRLean.Prove
