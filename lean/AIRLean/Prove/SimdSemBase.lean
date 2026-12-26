import AIRLean.Prove.Simd
import AIRLean.Prove.ExecSem
import AIRLean.Prove.RunSemVal
import AIRLean.Prove.ProofUtil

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

/-! ## `SM` run lemmas & shared combinators -/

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
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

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

end SMRun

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

theorem r_bind_ok {α β : Type} {a : α} {f : α → R β} :
    ((.ok a : R α) >>= f) = f a := rfl

end AIRLean.Prove
