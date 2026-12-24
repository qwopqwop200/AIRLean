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

/-- Shared lane-active check for concrete collectives. -/
private def cOn (act : Array (Option (Array Val))) (l : Nat) : Bool :=
  match act[l]? with | some (some _) => true | _ => false

/-- Shared lane-operand lookup for concrete collectives. -/
private def cArg (act : Array (Option (Array Val))) (l k : Nat) : R Val :=
  match act[l]? with
  | some (some a) => match a[k]? with
    | some v => pure v
    | none => throw (.unsupported "missing collective operand")
  | _ => throw (.unsupported "operand of an inactive lane")

/-- Shared modulo lookup for concrete `fillUp`/`fillDown` collectives. -/
private def cFillMod (act : Array (Option (Array Val))) (W l : Nat) : R Nat :=
  match act[l]? with
  | some (some a) => if a.size > 3 then do index (← cArg act l 3) else pure W
  | _ => pure W

/-- One concrete shuffle/broadcast/rotate/fill lane computation (returning the `Out`). -/
private def collShuffleLaneC (c : Coll) (act : Array (Option (Array Val))) (g W l : Nat) : R Out := do
  let own ← cArg act l 0
  let j := l - g
  let src : Option (Int × Bool) ← match c.kind with
    | .shuffle | .broadcast => do pure (some (((← index (← cArg act l 1)) : Int), false))
    | .shuffleDown => do
      let d ← index (← cArg act l 1)
      pure (if j + d < W then some (((j + d : Nat) : Int), false) else none)
    | .shuffleUp => do
      let d ← index (← cArg act l 1)
      pure (if d ≤ j then some (((j - d : Nat) : Int), false) else none)
    | .shuffleXor => do pure (some (((j ^^^ (← index (← cArg act l 1)) : Nat) : Int), false))
    | .rotateDown => do pure (some ((((j + (← index (← cArg act l 1))) % W : Nat) : Int), false))
    | .rotateUp => do
      pure (some ((((j + W - (← index (← cArg act l 1)) % W) % W : Nat) : Int), false))
    | .fillUp _ | .fillDown _ => do
      let d ← index (← cArg act l 2)
      let m ← cFillMod act W l
      let m := if m == 0 then W else m
      let base := j / m * m
      let kk := j - base
      if c.kind matches .fillUp _ then
        pure (if kk ≥ d then some (((base + kk - d : Nat) : Int), false)
          else some ((base : Int) + kk - d + m, true))
      else
        pure (if kk + d < m then some (((base + kk + d : Nat) : Int), false)
          else some ((base : Int) + kk + d - m, true))
    | _ => throw (.unsupported "collective kind")
  match src with
  | none => pure { val := own }
  | some (si, fill) =>
    let sl := g + si.toNat
    if 0 ≤ si ∧ si < W ∧ cOn act sl = true then
      pure { val := ← cArg act sl (if fill then 1 else 0) }
    else
      let constFill := match c.kind with | .fillUp cf | .fillDown cf => cf | _ => false
      pure { val := ← (if fill && constFill then cArg act l 1 else pure own), inactive := true }

/-- One subgroup iteration of `Sem.Group.collAll`, written with `foldlM`/`foldl`. -/
private def collSubgroupC (c : Coll) (act : Array (Option (Array Val))) (g W : Nat)
    (outs : Array Out) : R (Array Out) := do
  let lanes := (List.range' g W).filter (cOn act)
  match lanes with
  | [] => pure outs
  | l0 :: _ =>
    let red (op : RedOp) (s : Bool) (scan : Option Bool) : R (Array Out) := do
      let xs ← (Array.range W).mapM fun j => if cOn act (g + j) then some <$> cArg act (g + j) 0 else pure none
      reduceGroup op s c.ftz scan xs
    match c.kind with
    | .sync | .mma _ => pure outs
    | .reduce op s =>
      let rs ← red op s none
      pure (lanes.foldl (fun o l => o.set! l rs[l - g]!) outs)
    | .scan op s incl =>
      let rs ← red op s (some incl)
      pure (lanes.foldl (fun o l => o.set! l rs[l - g]!) outs)
    | .any | .all =>
      let r ← lanes.foldlM (fun acc l => do
        let b ← truthy (← cArg act l 0)
        pure (if c.kind == .all then acc && b else acc || b)) (c.kind == .all)
      pure (lanes.foldl (fun o l => o.set! l { val := .int 1 (if r then 1 else 0) }) outs)
    | .ballot w | .activeMask w =>
      let bits ← lanes.foldlM (fun (bits : UInt64) l => do
        let onBit ← if c.kind == .activeMask w then pure true else truthy (← cArg act l 0)
        if onBit then
          pure (bits ||| ((1 : UInt64) <<< (l - g).toUInt64))
        else pure bits) (0 : UInt64)
      pure (lanes.foldl (fun o l => o.set! l { val := .int w (bits &&& mask w) }) outs)
    | .isFirst =>
      pure (lanes.foldl (fun o l => o.set! l { val := .int 1 (if l == l0 then 1 else 0) }) outs)
    | .broadcastFirst =>
      let v ← cArg act l0 0
      pure (lanes.foldl (fun o l => o.set! l { val := v }) outs)
    | _ =>
      lanes.foldlM (fun outs l => do pure (outs.set! l (← collShuffleLaneC c act g W l))) outs

private def symArg (act : Array (Option (Array SV))) (l k : Nat) : SM SV :=
  match act[l]? with
  | some (some a) => match a[k]? with | some v => pure v | none => unsup "missing collective operand"
  | _ => unsup "operand of an inactive lane"

private def MmaMOK (ak : FKind) (V : Nat → PBV) (mS : Array (Array Arg)) (mC : Array (Array UInt64)) : Prop :=
  mS.size = 3 ∧ mC.size = 3 ∧
  ∀ i < 3, mS[i]!.size = 64 ∧ mC[i]!.size = 64 ∧
    ∀ p < 64, Int.u64 (mS[i]![p]!.val V ak.bits) = mC[i]![p]!

private def mmaOpndC (actC : Array (Option (Array Val))) (l i : Nat) : R Val :=
  match actC[l]? with
  | some (some a) => match a[i]? with
    | some v => pure v
    | none => throw (.unsupported "simdgroup_matrix multiply_accumulate operands")
  | _ => throw (.unsupported "operand of an inactive lane")

private def mmaStepE (rk ak : FKind) (p0 i : Nat) (m : Array (Array UInt64)) (poison undef : Bool)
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

private theorem sm_bind_ok {m : SM α} {f : α → SM β} {s s'' : SS} {b : β}
    (h : (m >>= f).run s = .ok (b, s'')) :
    ∃ a s', m.run s = .ok (a, s') ∧ (f a).run s' = .ok (b, s'') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    exact ⟨r.1, r.2, hr, h⟩

private theorem sm_pure_ok {a b : α} {s s' : SS} (h : (pure a : SM α).run s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem sm_throw_ok {e : String} {b : α} {s s' : SS}
    (h : (throw e : SM α).run s = .ok (b, s')) : False := by
  simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, liftM, monadLift,
    MonadLift.monadLift, bind, Except.bind, Except.error] at h
  cases h

private theorem sm_unsup_ok {e : String} {b : α} {s s' : SS}
    (h : (unsup e : SM α).run s = .ok (b, s')) : False := sm_throw_ok h

private theorem sm_liftD_ok {f : Dag → Dag × Arg} {a : Arg} {s s' : SS}
    (h : (liftD f).run s = .ok (a, s')) :
    f s.dag = (s'.dag, a) ∧ s'.obls = s.obls := by
  simp only [liftD, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem sm_modify_push_ok {a : Arg} {why : String} {u : Unit} {s s' : SS}
    (h : (modify (fun s : SS => { s with obls := s.obls.push (a, why) }) : SM Unit).run s = .ok (u, s')) :
    SLe s s' ∧ ∀ e, Good e s' → holds e.V a := by
  simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨⟨Dag.Sub.refl _, fun x hx => ?_⟩, fun e hg => hg.2 (a, why) ?_⟩
  · exact Array.mem_push.mpr (.inl hx)
  · exact Array.mem_push.mpr (.inr rfl)

private theorem sm_oblige_ok {a : Arg} {why : String} {u : Unit} {s s' : SS}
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

private theorem sm_or1_ok {a b r : Arg} {s s' : SS}
    (h : (liftD (·.or1 a b)).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ holds e.V a ∨ holds e.V b) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h
  obtain ⟨hs, hv⟩ := or1_val hf
  exact ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

private theorem sm_imp_ok {a b r : Arg} {s s' : SS}
    (h : (liftD (·.imp a b)).run s = .ok (r, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V r ↔ (holds e.V a → holds e.V b)) := by
  obtain ⟨hf, hob⟩ := sm_liftD_ok h
  obtain ⟨hs, hv⟩ := imp_val hf
  exact ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩

private theorem sm_mapM_ok {γ : Type} {f : γ → SM β}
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

private theorem sm_foldlM_ok {γ : Type} {f : β → γ → SM β} (l0 : List γ) (P : List γ → β → SS → Prop)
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

/-! ## Scalar helpers: `identInt`, `symRedInt`, `symFop` -/

private theorem mask_toNat {w : Nat} (hw : w ≤ 64) : (mask w).toNat = 2 ^ w - 1 := by
  have h := Sem.toNat_and_mask (UInt64.ofNat (2 ^ 64 - 1)) w hw
  have h1 : (UInt64.ofNat (2 ^ 64 - 1) &&& mask w) = mask w := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    have hlt : (mask w).toNat < 2 ^ 64 := (mask w).toNat_lt
    have hm : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by
      rw [UInt64.toNat_ofNat']
    rw [hm, Nat.and_comm]
    have hbv : BitVec.ofNat 64 (mask w).toNat &&& BitVec.allOnes 64 = BitVec.ofNat 64 (mask w).toNat :=
      BitVec.and_allOnes
    have hnat := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_allOnes,
      Nat.mod_eq_of_lt hlt] at hnat
    exact hnat
  rw [h1] at h
  have hm : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by
    rw [UInt64.toNat_ofNat']
  rw [hm] at h
  rw [h]
  have hpow : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  obtain ⟨k, hk⟩ := hpow
  have hk0 : 0 < k := by
    cases k with
    | zero => simp at hk
    | succ _ => exact Nat.zero_lt_succ _
  have hpw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [hk, show 2 ^ w * k - 1 = (2 ^ w - 1) + 2 ^ w * (k - 1) by
    cases k with | zero => omega | succ k' => simp only [Nat.mul_succ, Nat.add_sub_cancel]; omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem identInt_lt (op : RedOp) (s : Bool) {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64) :
    (identInt op s w).toNat < 2 ^ w := by
  have h2w : 1 < 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw0
    omega
  cases op with
  | sum | or | xor => simp [identInt]; omega
  | product => simp [identInt]; omega
  | and => simp [identInt, mask_toNat hw64]; omega
  | min =>
    cases s with
    | false =>
      simp only [identInt, Bool.false_eq_true, ↓reduceIte]
      rw [mask_toNat hw64]; omega
    | true =>
      simp only [identInt, ↓reduceIte]
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by decide : 1 < 64), mask_toNat hw64, Nat.shiftRight_eq_div_pow]
      omega
  | max =>
    cases s with
    | false => simp [identInt]; omega
    | true =>
      simp only [identInt, ↓reduceIte]
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : w - 1 < 64), Nat.shiftLeft_eq, Nat.one_mul]
      have hlt64 : 2 ^ (w - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Nat.mod_eq_of_lt hlt64]
      exact Nat.pow_lt_pow_right (by omega) (by omega)

private theorem u64_of_imm_lt {w : Nat} (hw64 : w ≤ 64) (x : UInt64) (hlt : x.toNat < 2 ^ w) (V : Nat → PBV) :
    Int.u64 ((Arg.imm x.toNat).val V w) = x := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat hw64]
  simp only [Arg.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

private theorem le_eq_bv {s : Bool} {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64) (a b : BitVec w) :
    Group.le s w (Int.u64 a) (Int.u64 b) = (if s then a.sle b else a.ule b) := by
  cases s with
  | false =>
    simp only [Group.le, Bool.false_eq_true, ↓reduceIte, BitVec.ule]
    change decide ((Int.u64 a).toNat ≤ (Int.u64 b).toNat) = decide (a.toNat ≤ b.toNat)
    rw [u64_toNat hw64, u64_toNat hw64]
  | true =>
    simp only [Group.le, ↓reduceIte]
    have hsb : ((1 : UInt64) <<< (w - 1).toUInt64).toNat = 2 ^ (w - 1) := by
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : w - 1 < 64), Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hxor : ∀ x : BitVec w, (Int.u64 x ^^^ ((1 : UInt64) <<< (w - 1).toUInt64)).toNat =
        if x.msb then x.toNat - 2 ^ (w - 1) else x.toNat + 2 ^ (w - 1) := by
      intro x
      rw [UInt64.toNat_xor, u64_toNat hw64, hsb]
      have hbw : x.toNat < 2 ^ w := x.isLt
      have hpow : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
        have := Nat.pow_succ 2 (w - 1); rw [show (w - 1).succ = w by omega] at this; omega
      have hbit : x.toNat.testBit (w - 1) = x.msb := by
        rw [BitVec.msb_eq_getLsbD_last]; rfl
      have h1 : (x.toNat ^^^ 2 ^ (w - 1)) =
          if x.toNat.testBit (w - 1) then x.toNat - 2 ^ (w - 1) else x.toNat + 2 ^ (w - 1) := by
        have hmsb_iff := BitVec.msb_eq_false_iff_two_mul_lt (x := x)
        by_cases hm : x.msb = true
        · have hge : 2 ^ (w - 1) ≤ x.toNat := by
            have : ¬ x.msb = false := by simp [hm]
            rw [hmsb_iff] at this; omega
          have hsub_lt : x.toNat - 2 ^ (w - 1) < 2 ^ (w - 1) := by omega
          have heq_sum : x.toNat = 2 ^ (w - 1) + (x.toNat - 2 ^ (w - 1)) := by omega
          have htb : x.toNat.testBit (w - 1) = true := by rw [hbit, hm]
          rw [ite_eq_left (by simp [htb])]
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases hi : i = w - 1
          · subst hi; simp [htb, Nat.testBit_lt_two_pow hsub_lt]
          · have hdec : decide (w - 1 = i) = false := by simp [Ne.symm hi]
            rw [hdec, Bool.xor_false]
            have hor : 2 ^ (w - 1) + (x.toNat - 2 ^ (w - 1)) = 2 ^ (w - 1) ||| (x.toNat - 2 ^ (w - 1)) := by
              simpa [Nat.shiftLeft_eq] using
                Nat.shiftLeft_add_eq_or_of_lt (a := 1) hsub_lt
            have htmp : (2 ^ (w - 1) + (x.toNat - 2 ^ (w - 1))).testBit i = (x.toNat - 2 ^ (w - 1)).testBit i := by
              rw [hor, Nat.testBit_or, Nat.testBit_two_pow]
              simp [Ne.symm hi]
            exact (congrArg (fun n => n.testBit i) heq_sum).trans htmp
        · have hmf : x.msb = false := by
            cases hx : x.msb with | true => exact absurd hx hm | false => rfl
          have hlt : x.toNat < 2 ^ (w - 1) := by
            have := hmsb_iff.mp hmf; omega
          have htb : x.toNat.testBit (w - 1) = false := by rw [hbit, hmf]
          rw [ite_eq_right (by simp [htb])]
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_xor, Nat.testBit_two_pow]
          have hor : 2 ^ (w - 1) + x.toNat = 2 ^ (w - 1) ||| x.toNat := by
            simpa [Nat.shiftLeft_eq] using
              Nat.shiftLeft_add_eq_or_of_lt (a := 1) hlt
          rw [Nat.add_comm x.toNat (2 ^ (w - 1)), hor, Nat.testBit_or, Nat.testBit_two_pow]
          by_cases hi : i = w - 1
          · subst hi; simp [htb]
          · have hdec : decide (w - 1 = i) = false := by simp [Ne.symm hi]
            rw [hdec, Bool.xor_false, Bool.false_or]
      rw [h1, hbit]
    change decide ((Int.u64 a ^^^ _).toNat ≤ (Int.u64 b ^^^ _).toNat) = a.sle b
    rw [hxor a, hxor b, BitVec.sle, BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond]
    have hpow : (2 : Nat) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      have := Nat.pow_succ 2 (w - 1); rw [show (w - 1).succ = w by omega] at this; omega
    have ha := a.isLt
    have hb := b.isLt
    cases hma : a.msb <;> cases hmb : b.msb <;> simp only [↓reduceIte, Bool.false_eq_true]
    · simp
    · have hlt_a : a.toNat < 2 ^ (w - 1) := by
        have := (BitVec.msb_eq_false_iff_two_mul_lt (x := a)).mp hma; omega
      have hge_b : 2 ^ (w - 1) ≤ b.toNat := by
        have : ¬ b.msb = false := by simp [hmb]
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at this; omega
      have h1 : ¬ (a.toNat + 2 ^ (w - 1) ≤ b.toNat - 2 ^ (w - 1)) := by omega
      have h2 : ¬ ((a.toNat : Int) ≤ (b.toNat : Int) - (2 : Int) ^ w) := by
        have hb' : (b.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast hb
        omega
      simp [h1, h2]
    · have hge_a : 2 ^ (w - 1) ≤ a.toNat := by
        have : ¬ a.msb = false := by simp [hma]
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at this; omega
      have hlt_b : b.toNat < 2 ^ (w - 1) := by
        have := (BitVec.msb_eq_false_iff_two_mul_lt (x := b)).mp hmb; omega
      have h1 : a.toNat - 2 ^ (w - 1) ≤ b.toNat + 2 ^ (w - 1) := by omega
      have h2 : (a.toNat : Int) - (2 : Int) ^ w ≤ (b.toNat : Int) := by
        have ha' : (a.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast ha
        omega
      simp [h1, h2]
    · have hge_a : 2 ^ (w - 1) ≤ a.toNat := by
        have : ¬ a.msb = false := by simp [hma]
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at this; omega
      have hge_b : 2 ^ (w - 1) ≤ b.toNat := by
        have : ¬ b.msb = false := by simp [hmb]
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at this; omega
      have hiff : (a.toNat - 2 ^ (w - 1) ≤ b.toNat - 2 ^ (w - 1)) ↔
          ((a.toNat : Int) - (2 : Int) ^ w ≤ (b.toNat : Int) - (2 : Int) ^ w) := by omega
      simp [hiff]

theorem symRedInt_ok {op : RedOp} {s : Bool} {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64)
    {a b r : Arg} {ss ss' : SS} (h : (symRedInt op s w a b).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' →
      Int.u64 (r.val e.V w) = redInt op s w (Int.u64 (a.val e.V w)) (Int.u64 (b.val e.V w)) := by
  unfold symRedInt at h
  cases op with
  | sum =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, Sem.toNat_and_mask _ _ hw64,
      UInt64.toNat_add, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_add]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64)).symm
  | product =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, Sem.toNat_and_mask _ _ hw64,
      UInt64.toNat_mul, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_mul]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64)).symm
  | and =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, UInt64.toNat_and,
      u64_toNat hw64, u64_toNat hw64, BitVec.toNat_and]
  | or =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, UInt64.toNat_or,
      u64_toNat hw64, u64_toNat hw64, BitVec.toNat_or]
  | xor =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, UInt64.toNat_xor,
      u64_toNat hw64, u64_toNat hw64, BitVec.toNat_xor]
  | min =>
    obtain ⟨leA, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨hf1, hob1⟩ := sm_liftD_ok h1
    obtain ⟨hf2, hob2⟩ := sm_liftD_ok h2
    obtain ⟨hs1, hv1⟩ := cmp_val (by cases s <;> simp) hf1
    obtain ⟨hs2, hv2⟩ := ite_val hf2
    refine ⟨⟨hs1.trans hs2, fun x hx => hob2 ▸ hob1 ▸ hx⟩, fun e hg => ?_⟩
    have hc1 := hv1 e.V e.m0 e.mf (hg.1.mono hs2)
    have hc2 := hv2 e.V e.m0 e.mf hg.1
    rw [hc2, redInt, le_eq_bv hw0 hw64]
    have hbit : (leA.val e.V 1).getLsbD 0 = (if s then (a.val e.V w).sle (b.val e.V w)
        else (a.val e.V w).ule (b.val e.V w)) := by
      rw [hc1]
      cases s <;> simp [Node.sem, BitVec.getLsbD_ofBool]
    rw [hbit]
    cases (if s then (a.val e.V w).sle (b.val e.V w) else (a.val e.V w).ule (b.val e.V w)) <;> rfl
  | max =>
    obtain ⟨leA, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨hf1, hob1⟩ := sm_liftD_ok h1
    obtain ⟨hf2, hob2⟩ := sm_liftD_ok h2
    obtain ⟨hs1, hv1⟩ := cmp_val (by cases s <;> simp) hf1
    obtain ⟨hs2, hv2⟩ := ite_val hf2
    refine ⟨⟨hs1.trans hs2, fun x hx => hob2 ▸ hob1 ▸ hx⟩, fun e hg => ?_⟩
    have hc1 := hv1 e.V e.m0 e.mf (hg.1.mono hs2)
    have hc2 := hv2 e.V e.m0 e.mf hg.1
    rw [hc2, redInt, le_eq_bv hw0 hw64]
    have hbit : (leA.val e.V 1).getLsbD 0 = (if s then (b.val e.V w).sle (a.val e.V w)
        else (b.val e.V w).ule (a.val e.V w)) := by
      rw [hc1]
      cases s <;> simp [Node.sem, BitVec.getLsbD_ofBool]
    rw [hbit]
    cases (if s then (b.val e.V w).sle (a.val e.V w) else (b.val e.V w).ule (a.val e.V w)) <;> rfl

private theorem fbin_approx_false (op : Float.FBin) {k : FKind} (hk : k ≠ .double) (ftz : Bool)
    (a b : UInt64) : (Float.binop op k ftz a b).approx = false := by
  cases k with
  | half => rfl
  | bfloat => rfl
  | float => cases ftz <;> rfl
  | double => exact absurd rfl hk

private theorem u64_eq_ofNat_toNat {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    UInt64.ofNat x.toNat = Int.u64 x := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat hw, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hw))]

private theorem symFop_ok {op : RedOp} {k : FKind} (hk : k ≠ .double) {ftz : Bool}
    {gs : Arg → Arg → SM Arg} {idn : UInt64}
    (h : symFop op k ftz = some (gs, idn)) :
    idn.toNat < 2 ^ k.bits ∧
    ∃ gc : UInt64 → UInt64 → Float.FRes,
      fop op k ftz = some (gc, idn) ∧
      (∀ x y, (gc x y).approx = false) ∧
      ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') →
        SLe ss ss' ∧ ∀ e, Good e ss' →
          Int.u64 (r.val e.V k.bits) =
            (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits := by
  unfold symFop at h; dsimp only at h
  have hk64 : k.bits ≤ 64 := fkind_bits_le k
  have hkd : (k == .double) = false := by cases k <;> simp_all
  cases op with
  | sum =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cases k <;> simp_all [Float.signBit, FKind.bits], Float.binop .add k ftz,
      by simp [fop], fun x y => fbin_approx_false .add hk ftz x y, fun a b ss r ss' hr => ?_⟩
    obtain ⟨hf, hob⟩ := sm_liftD_ok hr
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have heq := u64_opq_eq (o := .fbin .add k ftz) hk64 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
    exact heq
  | product =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cases k <;> simp_all [Float.one, FKind.bits], Float.binop .mul k ftz,
      by simp [fop], fun x y => fbin_approx_false .mul hk ftz x y, fun a b ss r ss' hr => ?_⟩
    obtain ⟨hf, hob⟩ := sm_liftD_ok hr
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have heq := u64_opq_eq (o := .fbin .mul k ftz) hk64 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
    exact heq
  | min =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cases k <;> simp_all [Float.qnan, FKind.bits],
      fun x y => ⟨fpick false (ftz && (k == .float || k == .bfloat)) k x y,
        k == .double && Sem.Float.isNaN .double x && Sem.Float.isNaN .double y⟩,
      by simp [fop], fun _ _ => by simp [hkd], fun a b ss r ss' hr => ?_⟩
    obtain ⟨hf, hob⟩ := sm_liftD_ok hr
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have heq := u64_opq_eq (o := .fpick false (ftz && (k == .float || k == .bfloat)) k)
      hk64 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
    exact heq
  | max =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cases k <;> simp_all [Float.qnan, FKind.bits],
      fun x y => ⟨fpick true (ftz && (k == .float || k == .bfloat)) k x y,
        k == .double && Sem.Float.isNaN .double x && Sem.Float.isNaN .double y⟩,
      by simp [fop], fun _ _ => by simp [hkd], fun a b ss r ss' hr => ?_⟩
    obtain ⟨hf, hob⟩ := sm_liftD_ok hr
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have heq := u64_opq_eq (o := .fpick true (ftz && (k == .float || k == .bfloat)) k)
      hk64 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
    exact heq
  | and | or | xor => cases h

/-! ## `sklansky`, `butterfly`, `floatCol` -/

private theorem forIn_range'_yield {α : Type} (f : Nat → α → α) :
    ∀ (l : List Nat) (a : α),
      (forIn (m := Id) l a (fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))).run =
        l.foldl (fun acc i => f i acc) a
  | [], _ => rfl
  | x :: l, a => by
    simp only [List.forIn_cons, pure, bind, List.foldl_cons]
    exact forIn_range'_yield f l (f x a)

private theorem forIn_range'_id {α : Type} (n : Nat) (f : Nat → α → α) (a : α) :
    (forIn [0:n] a (fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))).run =
      (List.range n).foldl (fun acc i => f i acc) a := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [0:n]) (init := a)
    (f := fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  have hrg : List.range' 0 n 1 = List.range n := (List.range_eq_range').symm
  rw [h, hrg]
  exact forIn_range'_yield f (List.range n) a

private theorem symSklanskyStep_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    {d : Nat} {v v' : Array Arg} {ss ss' : SS}
    (h : (symSklanskyStep gs d v).run ss = .ok (v', ss')) :
    SLe ss ss' ∧ v'.size = v.size ∧
    ∀ e, Good e ss' → ∀ vC : Array UInt64, vC.size = v.size →
      (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
      let res := (List.range v.size).foldl (fun (p : Array UInt64 × Bool) i =>
        if (i / d) % 2 == 1 then
          let r := gc p.1[i / (2 * d) * (2 * d) + d - 1]! p.1[i]!
          (p.1.set! i r.bits, p.2 || r.approx)
        else p) (vC, false)
      res.1.size = v.size ∧ res.2 = false ∧
      ∀ i < v.size, Int.u64 (v'[i]!.val e.V k.bits) = res.1[i]! := by
  unfold symSklanskyStep at h
  have hfold := sm_foldlM_ok (List.range v.size)
    (fun xs acc s => acc.size = v.size ∧
      ∀ e, Good e s → ∀ vC : Array UInt64, vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := xs.foldl (fun (p : Array UInt64 × Bool) i =>
          if (i / d) % 2 == 1 then
            let r := gc p.1[i / (2 * d) * (2 * d) + d - 1]! p.1[i]!
            (p.1.set! i r.bits, p.2 || r.approx)
          else p) (vC, false)
        res.1.size = v.size ∧ res.2 = false ∧
        ∀ i < v.size, Int.u64 (acc[i]!.val e.V k.bits) = res.1[i]!)
    (fun xs i rest acc s acc1 s1 hxs hinv hst => by
      have hi_eq := range_elem hxs
      have hi_lt : i < v.size := by
        have := congrArg List.length hxs; simp at this; omega
      obtain ⟨hsz, hprev⟩ := hinv
      by_cases hodd : ((i / d) % 2 == 1) = true
      · simp only [hodd, ↓reduceIte] at hst
        obtain ⟨r, s0, hr, hp⟩ := sm_bind_ok hst
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hp
        obtain ⟨hle, hvr⟩ := hg _ _ _ _ _ hr
        refine ⟨hle, by rw [Array.set!, Array.size_setIfInBounds, hsz], fun e hge vC hvSz hvEq => ?_⟩
        obtain ⟨hrSz, hrAp, hrEq⟩ := hprev e (hge.mono hle) vC hvSz hvEq
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hodd, ↓reduceIte]
        generalize hp0 : xs.foldl _ (vC, false) = p0 at hrSz hrAp hrEq ⊢
        refine ⟨by rw [Array.set!, Array.size_setIfInBounds, hrSz], by simp [hrAp, hgc_ap], fun j hj => ?_⟩
        have hj1 : j < (acc.set! i r).size := by rw [Array.set!, Array.size_setIfInBounds, hsz]; exact hj
        have hj2 : j < (p0.1.set! i (gc p0.1[i / (2 * d) * (2 * d) + d - 1]! p0.1[i]!).bits).size := by
          rw [Array.set!, Array.size_setIfInBounds, hrSz]; exact hj
        rw [getElem!_pos _ j hj1, getElem!_pos _ j hj2]
        by_cases hji : i = j
        · subst hji
          simp only [Array.set!, Array.getElem_setIfInBounds_self]
          rw [hvr e hge]
          have hidx_lt : i / (2 * d) * (2 * d) + d - 1 < v.size := by
            have hd0 : 0 < d := by
              cases d with
              | zero => simp at hodd
              | succ _ => exact Nat.zero_lt_succ _
            have hq : i / (2 * d) * (2 * d) + d ≤ i := by
              have hdiv : i / d = 2 * (i / (2 * d)) + (i / d) % 2 := by
                have hdm := (Nat.div_add_mod (i / d) 2).symm
                rw [Nat.div_div_eq_div_mul, Nat.mul_comm d 2] at hdm
                exact hdm
              have hrem : (i / d) % 2 = 1 := beq_iff_eq.mp hodd
              have hle_i : i / d * d ≤ i := Nat.div_mul_le_self i d
              rw [hdiv, hrem, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_assoc] at hle_i
              omega
            omega
          rw [hrEq (i / (2 * d) * (2 * d) + d - 1) hidx_lt, hrEq i hi_lt]
        · rw [show (acc.set! i r)[j]'hj1 = acc[j]'(by omega) by
            simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < acc.size) hji]]
          rw [show (p0.1.set! i _)[j]'hj2 = p0.1[j]'(by omega) by
            simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < p0.1.size) hji]]
          rw [← getElem!_pos acc j (by omega), ← getElem!_pos p0.1 j (by omega)]
          exact hrEq j hj
      · have hf : ((i / d) % 2 == 1) = false := by cases hx : ((i / d) % 2 == 1) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hst
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hst
        refine ⟨SLe.refl _, hsz, fun e hge vC hvSz hvEq => ?_⟩
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hf, Bool.false_eq_true, ↓reduceIte]
        exact hprev e hge vC hvSz hvEq)
    (List.range v.size) [] v ss v' ss' rfl
    ⟨rfl, fun _ _ vC hvSz hvEq => ⟨hvSz, rfl, hvEq⟩⟩ h
  obtain ⟨hle, hsz, hres⟩ := hfold
  exact ⟨hle, hsz, hres⟩

private theorem symSklanskyLoop_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits) :
    ∀ (fuel d : Nat) (v v' : Array Arg) (ss ss' : SS),
      (symSklanskyLoop gs fuel d v).run ss = .ok (v', ss') →
      SLe ss ss' ∧ v'.size = v.size ∧
      ∀ e, Good e ss' → ∀ (vC : Array UInt64), vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := (forIn (m := Id) (List.range' 0 fuel 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
        res.1.size = v.size ∧ res.2.1 = false ∧
        ∀ i < v.size, Int.u64 (v'[i]!.val e.V k.bits) = res.1[i]!
  | 0, d, v, v', ss, ss', h => by
    unfold symSklanskyLoop at h
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, rfl, fun _ _ vC hvSz hvEq => ⟨hvSz, rfl, hvEq⟩⟩
  | fuel + 1, d, v, v', ss, ss', h => by
    unfold symSklanskyLoop at h
    by_cases hge : d ≥ v.size
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      refine ⟨SLe.refl _, rfl, fun _ _ vC hvSz hvEq => ?_⟩
      simp only [List.range'_succ, List.forIn_cons, hge, ↓reduceIte, pure, Id.run]
      exact ⟨hvSz, rfl, hvEq⟩
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨v1, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨le1, hsz1, hst1⟩ := symSklanskyStep_ok hgc_ap hg h1
      obtain ⟨le2, hsz2, hst2⟩ := symSklanskyLoop_ok hgc_ap hg fuel (2 * d) v1 v' s1 ss' h2
      refine ⟨le1.trans le2, hsz2.trans hsz1, fun e hge' vC hvSz hvEq => ?_⟩
      obtain ⟨h1Sz, h1Ap, h1Eq⟩ := hst1 e (hge'.mono le2) vC hvSz hvEq
      generalize hp1 : (List.range v.size).foldl _ (vC, false) = p1 at h1Sz h1Ap h1Eq
      have h2res := hst2 e hge' p1.1 (h1Sz.trans hsz1.symm) (fun i hi => h1Eq i (by omega))
      have hshift : ∀ (l1 l2 : List Nat) (st : Array UInt64 × Bool × Nat),
          l1.length = l2.length →
          (forIn (m := Id) l1 st fun _ p =>
            if p.2.2 ≥ v.size then (pure (.done p) : Id _)
            else
              let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
                if (i / p.2.2) % 2 == 1 then
                  let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                  (q.1.set! i r.bits, q.2 || r.approx)
                else q) (p.1, p.2.1)
              (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) =
          (forIn (m := Id) l2 st fun _ p =>
            if p.2.2 ≥ v.size then (pure (.done p) : Id _)
            else
              let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
                if (i / p.2.2) % 2 == 1 then
                  let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                  (q.1.set! i r.bits, q.2 || r.approx)
                else q) (p.1, p.2.1)
              (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
        intro l1; induction l1 with
        | nil => intro l2 st hl; cases l2 with | nil => rfl | cons => simp at hl
        | cons _ l1 ih =>
          intro l2 st hl; cases l2 with
          | nil => simp at hl
          | cons _ l2 =>
            simp only [List.forIn_cons]
            split
            · rfl
            · exact ih l2 _ (Nat.succ.inj hl)
      have hstep : (forIn (m := Id) (List.range' 0 (fuel + 1) 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run =
        (forIn (m := Id) (List.range' 1 fuel 1) (p1.1, false, 2 * d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run := by
        rw [List.range'_succ, List.forIn_cons]
        simp only [hge, ↓reduceIte, hp1, h1Ap, Nat.zero_add]; rfl
      have hsh := congrArg Id.run (hshift (List.range' 1 fuel 1) (List.range' 0 fuel 1) (p1.1, false, 2 * d) (by simp))
      dsimp only
      rw [hstep, hsh]
      rw [hsz1] at h2res
      exact h2res

private theorem symSklansky_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    {xs xs' : Array Arg} {ss ss' : SS}
    (h : (symSklansky gs xs).run ss = .ok (xs', ss')) :
    SLe ss ss' ∧ xs'.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      (sklansky gc xsC).1.size = xs.size ∧ (sklansky gc xsC).2 = false ∧
      ∀ i < xs.size, Int.u64 (xs'[i]!.val e.V k.bits) = (sklansky gc xsC).1[i]! := by
  obtain ⟨hle, hsz, hloop⟩ := symSklanskyLoop_ok hgc_ap hg xs.size 1 xs xs' ss ss' h
  refine ⟨hle, hsz, fun e hge xsC hvSz hvEq => ?_⟩
  have hl := hloop e hge xsC hvSz hvEq
  have hsk : sklansky gc xsC =
      let res := (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else
          let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              (q.1.set! i r.bits, q.2 || r.approx)
            else q) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
      (res.1, res.2.1) := by
    unfold sklansky
    simp only [Id.run, hvSz]
    have houter := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [0:xs.size])
      (init := (xsC, false, 1))
      (f := fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              pure (.yield (q.1.set! i r.bits, q.2 || r.approx))
            else pure (.yield q)
          pure (.yield (q.1, q.2, 2 * p.2.2)))
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at houter
    have hinner : ∀ (d : Nat) (q0 : Array UInt64 × Bool),
        (forIn [0:xs.size] q0 fun i q =>
          if (i / d) % 2 == 1 then
            let r := gc q.1[i / (2 * d) * (2 * d) + d - 1]! q.1[i]!
            (pure (.yield (q.1.set! i r.bits, q.2 || r.approx)) : Id _)
          else (pure (.yield q) : Id _)) =
        (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
          if (i / d) % 2 == 1 then
            let r := gc q.1[i / (2 * d) * (2 * d) + d - 1]! q.1[i]!
            (q.1.set! i r.bits, q.2 || r.approx)
          else q) q0 := by
      intro d q0
      have hi := forIn_range'_id xs.size (fun i (q : Array UInt64 × Bool) =>
        if (i / d) % 2 == 1 then
          let r := gc q.1[i / (2 * d) * (2 * d) + d - 1]! q.1[i]!
          (q.1.set! i r.bits, q.2 || r.approx)
        else q) q0
      rw [← hi]
      change (forIn [0:xs.size] q0 _) = (forIn [0:xs.size] q0 _)
      congr 1; funext i q; split <;> rfl
    have hcongr : ∀ (l : List Nat) (st : Array UInt64 × Bool × Nat),
        (forIn (m := Id) l st fun _ p =>
          if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
          else do
            let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                pure (.yield (q.1.set! i r.bits, q.2 || r.approx))
              else pure (.yield q)
            pure (.yield (q.1, q.2, 2 * p.2.2))) =
        (forIn (m := Id) l st fun _ p =>
          if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
          else
            let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons _ l ihl =>
        intro st
        simp only [List.forIn_cons]
        split
        · rfl
        · have h1 := hinner st.2.2 (st.1, st.2.1)
          have hstep : (do
              let q ← forIn (m := Id) [0:xs.size] (st.1, st.2.1) fun i q =>
                if (i / st.2.2) % 2 == 1 then
                  let r := gc q.1[i / (2 * st.2.2) * (2 * st.2.2) + st.2.2 - 1]! q.1[i]!
                  (pure (ForInStep.yield (q.1.set! i r.bits, q.2 || r.approx)) : Id _)
                else (pure (ForInStep.yield q) : Id _)
              (pure (ForInStep.yield (q.1, q.2, 2 * st.2.2)) : Id _)) =
            (pure (ForInStep.yield ((List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / st.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * st.2.2) * (2 * st.2.2) + st.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (st.1, st.2.1) |>.1,
              (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / st.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * st.2.2) * (2 * st.2.2) + st.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (st.1, st.2.1) |>.2, 2 * st.2.2)) : Id _) := by
            rw [h1]; rfl
          rw [hstep]
          exact ihl _
    have hfor : (forIn [0:xs.size] (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              pure (.yield (q.1.set! i r.bits, q.2 || r.approx))
            else pure (.yield q)
          pure (.yield (q.1, q.2, 2 * p.2.2))) =
      (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else
          let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              (q.1.set! i r.bits, q.2 || r.approx)
            else q) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
      rw [houter, hcongr]
    exact congrArg (fun r => (r.1, r.2.1)) hfor
  rw [hsk]
  exact hl

private theorem nat_xor_lt_two_pow {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) : a ^^^ b < 2 ^ m := by
  have h := (BitVec.ofNat m a ^^^ BitVec.ofNat m b).isLt
  rwa [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

private theorem symButterflyStep_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    {d : Nat} {v w' : Array Arg} {ss ss' : SS}
    (hpow : ∃ m, v.size = 2 ^ m) (hd : d < v.size)
    (h : (symButterflyStep gs d v).run ss = .ok (w', ss')) :
    SLe ss ss' ∧ w'.size = v.size ∧
    ∀ e, Good e ss' → ∀ vC : Array UInt64, vC.size = v.size →
      (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
      let res := (List.range v.size).foldl (fun (p : Array UInt64 × Bool) i =>
        let r := gc vC[i]! vC[i ^^^ d]!
        (p.1.set! i r.bits, p.2 || r.approx)) (vC, false)
      res.1.size = v.size ∧ res.2 = false ∧
      ∀ i < v.size, Int.u64 (w'[i]!.val e.V k.bits) = res.1[i]! := by
  obtain ⟨m, hm⟩ := hpow
  unfold symButterflyStep at h
  have hfold := sm_foldlM_ok (List.range v.size)
    (fun xs acc s => acc.size = v.size ∧
      ∀ e, Good e s → ∀ vC : Array UInt64, vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := xs.foldl (fun (p : Array UInt64 × Bool) i =>
          let r := gc vC[i]! vC[i ^^^ d]!
          (p.1.set! i r.bits, p.2 || r.approx)) (vC, false)
        res.1.size = v.size ∧ res.2 = false ∧
        ∀ i < v.size, Int.u64 (acc[i]!.val e.V k.bits) = res.1[i]!)
    (fun xs i rest acc s acc1 s1 hxs hinv hst => by
      have hi_eq := range_elem hxs
      have hi_lt : i < v.size := by
        have := congrArg List.length hxs; simp at this; omega
      obtain ⟨hsz, hprev⟩ := hinv
      obtain ⟨r, s0, hr, hp⟩ := sm_bind_ok hst
      obtain ⟨rfl, rfl⟩ := sm_pure_ok hp
      obtain ⟨hle, hvr⟩ := hg _ _ _ _ _ hr
      refine ⟨hle, by rw [Array.set!, Array.size_setIfInBounds, hsz], fun e hge vC hvSz hvEq => ?_⟩
      obtain ⟨hrSz, hrAp, hrEq⟩ := hprev e (hge.mono hle) vC hvSz hvEq
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hp0 : xs.foldl _ (vC, false) = p0 at hrSz hrAp hrEq ⊢
      refine ⟨by rw [Array.set!, Array.size_setIfInBounds, hrSz], by simp [hrAp, hgc_ap], fun j hj => ?_⟩
      have hj1 : j < (acc.set! i r).size := by rw [Array.set!, Array.size_setIfInBounds, hsz]; exact hj
      have hj2 : j < (p0.1.set! i (gc vC[i]! vC[i ^^^ d]!).bits).size := by
        rw [Array.set!, Array.size_setIfInBounds, hrSz]; exact hj
      rw [getElem!_pos _ j hj1, getElem!_pos _ j hj2]
      by_cases hji : i = j
      · subst hji
        simp only [Array.set!, Array.getElem_setIfInBounds_self]
        have hxor_lt : i ^^^ d < v.size := by
          rw [hm]; exact nat_xor_lt_two_pow (hm ▸ hi_lt) (hm ▸ hd)
        rw [hvr e hge, hvEq i hi_lt, hvEq (i ^^^ d) hxor_lt]
      · rw [show (acc.set! i r)[j]'hj1 = acc[j]'(by omega) by
          simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < acc.size) hji]]
        rw [show (p0.1.set! i _)[j]'hj2 = p0.1[j]'(by omega) by
          simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < p0.1.size) hji]]
        rw [← getElem!_pos acc j (by omega), ← getElem!_pos p0.1 j (by omega)]
        exact hrEq j hj)
    (List.range v.size) [] v ss w' ss' rfl
    ⟨rfl, fun _ _ vC hvSz hvEq => ⟨hvSz, rfl, hvEq⟩⟩ h
  exact hfold

private theorem symButterflyLoop_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits) :
    ∀ (fuel d : Nat) (v : Array Arg) (r : Arg) (ss ss' : SS),
      (∃ m, v.size = 2 ^ m) →
      (symButterflyLoop gs fuel d v).run ss = .ok (r, ss') →
      SLe ss ss' ∧
      ∀ e, Good e ss' → ∀ (vC : Array UInt64), vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := (forIn (m := Id) (List.range' 0 fuel 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
        res.2.1 = false ∧ Int.u64 (r.val e.V k.bits) = res.1[0]!
  | 0, d, v, r, ss, ss', hpow, h => by
    have hpos : 0 < v.size := by obtain ⟨m, hm⟩ := hpow; rw [hm]; exact Nat.two_pow_pos m
    unfold symButterflyLoop at h
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, fun _ _ vC _ hvEq => ⟨rfl, hvEq 0 hpos⟩⟩
  | fuel + 1, d, v, r, ss, ss', hpow, h => by
    have hpos : 0 < v.size := by obtain ⟨m, hm⟩ := hpow; rw [hm]; exact Nat.two_pow_pos m
    unfold symButterflyLoop at h
    by_cases hge : d ≥ v.size
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      refine ⟨SLe.refl _, fun _ _ vC _ hvEq => ?_⟩
      simp only [List.range'_succ, List.forIn_cons, hge, ↓reduceIte, pure, Id.run]
      exact ⟨rfl, hvEq 0 hpos⟩
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨v1, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨le1, hsz1, hst1⟩ := symButterflyStep_ok hgc_ap hg hpow (by omega) h1
      obtain ⟨le2, hst2⟩ := symButterflyLoop_ok hgc_ap hg fuel (2 * d) v1 r s1 ss'
        (by obtain ⟨m, hm⟩ := hpow; exact ⟨m, by omega⟩) h2
      refine ⟨le1.trans le2, fun e hge' vC hvSz hvEq => ?_⟩
      obtain ⟨h1Sz, h1Ap, h1Eq⟩ := hst1 e (hge'.mono le2) vC hvSz hvEq
      generalize hp1 : (List.range v.size).foldl _ (vC, false) = p1 at h1Sz h1Ap h1Eq
      have h2res := hst2 e hge' p1.1 (h1Sz.trans hsz1.symm) (fun i hi => h1Eq i (by omega))
      have hshift : ∀ (l1 l2 : List Nat) (st : Array UInt64 × Bool × Nat),
          l1.length = l2.length →
          (forIn (m := Id) l1 st fun _ p =>
            if p.2.2 ≥ v.size then (pure (.done p) : Id _)
            else
              let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
                let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
                (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
              (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) =
          (forIn (m := Id) l2 st fun _ p =>
            if p.2.2 ≥ v.size then (pure (.done p) : Id _)
            else
              let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
                let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
                (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
              (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
        intro l1; induction l1 with
        | nil => intro l2 st hl; cases l2 with | nil => rfl | cons => simp at hl
        | cons _ l1 ih =>
          intro l2 st hl; cases l2 with
          | nil => simp at hl
          | cons _ l2 =>
            simp only [List.forIn_cons]
            split
            · rfl
            · exact ih l2 _ (Nat.succ.inj hl)
      have hstep : (forIn (m := Id) (List.range' 0 (fuel + 1) 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run =
        (forIn (m := Id) (List.range' 1 fuel 1) (p1.1, false, 2 * d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run := by
        rw [List.range'_succ, List.forIn_cons]
        simp only [hge, ↓reduceIte, hp1, h1Ap, Nat.zero_add]; rfl
      have hsh := congrArg Id.run (hshift (List.range' 1 fuel 1) (List.range' 0 fuel 1) (p1.1, false, 2 * d) (by simp))
      dsimp only
      rw [hstep, hsh]
      rw [hsz1] at h2res
      exact h2res

private theorem symButterfly_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    {xs : Array Arg} (hpow : ∃ m, xs.size = 2 ^ m) {r : Arg} {ss ss' : SS}
    (h : (symButterfly gs xs).run ss = .ok (r, ss')) :
    SLe ss ss' ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      (butterfly gc xsC).2 = false ∧ Int.u64 (r.val e.V k.bits) = (butterfly gc xsC).1 := by
  obtain ⟨hle, hloop⟩ := symButterflyLoop_ok hgc_ap hg xs.size 1 xs r ss ss' hpow h
  refine ⟨hle, fun e hge xsC hvSz hvEq => ?_⟩
  have hl := hloop e hge xsC hvSz hvEq
  have hbt : butterfly gc xsC =
      let res := (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else
          let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
      (res.1[0]!, res.2.1) := by
    unfold butterfly
    simp only [Id.run, hvSz]
    have houter := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [0:xs.size])
      (init := (xsC, false, 1))
      (f := fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.2.1, p.1) fun i q =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            pure (.yield (q.1 || r.approx, q.2.set! i r.bits))
          pure (.yield (q.2, q.1, 2 * p.2.2)))
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at houter
    have hinner : ∀ (d : Nat) (v0 : Array UInt64) (q0 : Array UInt64 × Bool),
        (forIn (m := Id) [0:xs.size] (q0.2, q0.1) fun i q =>
          let r := gc v0[i]! v0[i ^^^ d]!
          (pure (.yield (q.1 || r.approx, q.2.set! i r.bits)) : Id _)) =
        let res := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
          let r := gc v0[i]! v0[i ^^^ d]!
          (q.1.set! i r.bits, q.2 || r.approx)) q0
        (res.2, res.1) := by
      intro d v0 q0
      have hi := forIn_range'_id xs.size (fun i (q : Bool × Array UInt64) =>
        let r := gc v0[i]! v0[i ^^^ d]!
        (q.1 || r.approx, q.2.set! i r.bits)) (q0.2, q0.1)
      have hswap : ∀ (l : List Nat) (st : Array UInt64 × Bool),
          l.foldl (fun (q : Bool × Array UInt64) i =>
            let r := gc v0[i]! v0[i ^^^ d]!
            (q.1 || r.approx, q.2.set! i r.bits)) (st.2, st.1) =
          let res := l.foldl (fun (q : Array UInt64 × Bool) i =>
            let r := gc v0[i]! v0[i ^^^ d]!
            (q.1.set! i r.bits, q.2 || r.approx)) st
          (res.2, res.1) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x l ih =>
          intro st
          exact ih (st.1.set! x (gc v0[x]! v0[x ^^^ d]!).bits, st.2 || (gc v0[x]! v0[x ^^^ d]!).approx)
      exact hi.trans (hswap (List.range xs.size) q0)
    have hcongr : ∀ (l : List Nat) (st : Array UInt64 × Bool × Nat),
        (forIn (m := Id) l st fun _ p =>
          if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
          else do
            let q ← forIn [0:xs.size] (p.2.1, p.1) fun i q =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              pure (.yield (q.1 || r.approx, q.2.set! i r.bits))
            pure (.yield (q.2, q.1, 2 * p.2.2))) =
        (forIn (m := Id) l st fun _ p =>
          if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
          else
            let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons _ l ihl =>
        intro st
        simp only [List.forIn_cons]
        split
        · rfl
        · have h1 := hinner st.2.2 st.1 (st.1, st.2.1)
          have hstep : (do
              let q ← forIn (m := Id) [0:xs.size] (st.2.1, st.1) fun i q =>
                let r := gc st.1[i]! st.1[i ^^^ st.2.2]!
                (pure (ForInStep.yield (q.1 || r.approx, q.2.set! i r.bits)) : Id _)
              (pure (ForInStep.yield (q.2, q.1, 2 * st.2.2)) : Id _)) =
            (pure (ForInStep.yield ((List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc st.1[i]! st.1[i ^^^ st.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (st.1, st.2.1) |>.1,
              (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc st.1[i]! st.1[i ^^^ st.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (st.1, st.2.1) |>.2, 2 * st.2.2)) : Id _) := by
            rw [h1]; rfl
          rw [hstep]
          exact ihl _
    have hfor : (forIn (m := Id) [0:xs.size] (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.2.1, p.1) fun i q =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            pure (.yield (q.1 || r.approx, q.2.set! i r.bits))
          pure (.yield (q.2, q.1, 2 * p.2.2))) =
      (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else
          let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
      rw [houter, hcongr]
    exact congrArg (fun r => (r.1[0]!, r.2.1)) hfor
  rw [hbt]
  exact hl

private theorem symFloatCol_minmax_ok {op : RedOp} {k : FKind} {ftz : Bool}
    {gs : Arg → Arg → SM Arg} {gc : UInt64 → UInt64 → Float.FRes} {idn : UInt64}
    {xs rs : Array Arg} {ss ss' : SS}
    (hk : k ≠ .double) (hkd : (k == .double) = false) (hk64 : k.bits ≤ 64)
    (hidn_lt : idn.toNat < 2 ^ k.bits) (hfopC : fop op k ftz = some (gc, idn))
    (hop : op = .min ∨ op = .max)
    (hgs : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    (h : (do let r ← xs.toList.foldlM gs (.imm idn.toNat); pure (Array.replicate xs.size r)).run ss = .ok (rs, ss')) :
    k ≠ .double ∧ SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      ∃ rsC : Array UInt64, floatCol op k ftz none xsC = .ok (rsC, false) ∧
        rsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (rs[i]!.val e.V k.bits) = rsC[i]! := by
  obtain ⟨r, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
  have hfold := sm_foldlM_ok xs.toList
    (fun done acc s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      Int.u64 (acc.val e.V k.bits) =
        (xsC.toList.take done.length).foldl (fun a b => (gc a b).bits) idn)
    (fun done x rest acc s acc1 s1 hdone hinv hst => by
      obtain ⟨hle, hvr⟩ := hgs acc x s acc1 s1 hst
      refine ⟨hle, fun e hge xsC hvSz hvEq => ?_⟩
      have hlen : done.length < xs.size := by
        have := congrArg List.length hdone; simp at this; omega
      have hx_eq : x = xs[done.length]! := by
        have := congrArg (fun l => l[done.length]?) hdone
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero] at this
        rw [getElem!_pos xs done.length hlen]
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem hlen] using this
      have htake : xsC.toList.take (done.length + 1) =
          xsC.toList.take done.length ++ [xsC[done.length]!] := by
        rw [List.take_add_one, getElem!_pos xsC done.length (by omega)]
        simp [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : done.length < xsC.size)]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hvr e hge,
        hinv e (hge.mono hle) xsC hvSz hvEq, hx_eq, hvEq done.length hlen])
    xs.toList [] (.imm idn.toNat) ss r ss' rfl
    (fun e _ _ _ _ => u64_of_imm_lt hk64 idn hidn_lt e.V) h1
  obtain ⟨hle, hres⟩ := hfold
  refine ⟨hk, hle, by simp, fun e hge xsC hvSz hvEq => ?_⟩
  refine ⟨Array.replicate xsC.size (xsC.foldl (fun a b => (gc a b).bits) idn), ?_,
    by simp [hvSz], fun i hi => ?_⟩
  · rcases hop with rfl | rfl <;> (unfold floatCol; simp only [hfopC, hkd, Bool.false_and]; rfl)
  · have hr := hres e hge xsC hvSz hvEq
    have hfold_eq : (xsC.toList.take xs.toList.length).foldl (fun a b => (gc a b).bits) idn =
        xsC.foldl (fun a b => (gc a b).bits) idn := by
      have htake : xsC.toList.take xs.toList.length = xsC.toList := by
        rw [List.take_of_length_le]; simp [hvSz]
      rw [htake]; rcases xsC with ⟨lC⟩; simp [List.foldl_toArray']
    simp only [List.nil_append] at hr
    rw [hfold_eq] at hr
    rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos _ i (by simp [hvSz]; exact hi)]
    simp [hr]

private theorem symFloatCol_butterfly_ok {op : RedOp} {k : FKind} {ftz : Bool}
    {gs : Arg → Arg → SM Arg} {gc : UInt64 → UInt64 → Float.FRes} {idn : UInt64}
    {xs rs : Array Arg} (hpow : ∃ m, xs.size = 2 ^ m) {ss ss' : SS}
    (hk : k ≠ .double) (hfopC : fop op k ftz = some (gc, idn))
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hop : op ≠ .min ∧ op ≠ .max)
    (hgs : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    (h : (do let r ← symButterfly gs xs; pure (Array.replicate xs.size r)).run ss = .ok (rs, ss')) :
    k ≠ .double ∧ SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      ∃ rsC : Array UInt64, floatCol op k ftz none xsC = .ok (rsC, false) ∧
        rsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (rs[i]!.val e.V k.bits) = rsC[i]! := by
  obtain ⟨r, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
  obtain ⟨hle, hbt⟩ := symButterfly_ok hgc_ap hgs hpow h1
  refine ⟨hk, hle, by simp, fun e hge xsC hvSz hvEq => ?_⟩
  obtain ⟨hap, hval⟩ := hbt e hge xsC hvSz hvEq
  refine ⟨Array.replicate xsC.size (butterfly gc xsC).1, ?_, by simp [hvSz], fun i hi => ?_⟩
  · cases op with
    | min => exact absurd rfl hop.1
    | max => exact absurd rfl hop.2
    | sum | product | and | or | xor => unfold floatCol; simp only [hfopC, hap]; rfl
  · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos _ i (by simp [hvSz]; exact hi)]
    simp [hval]

private theorem symFloatCol_scan_ok {op : RedOp} {k : FKind} {ftz incl : Bool}
    {gs : Arg → Arg → SM Arg} {gc : UInt64 → UInt64 → Float.FRes} {idn : UInt64}
    {xs rs : Array Arg} {ss ss' : SS}
    (hk : k ≠ .double) (hk64 : k.bits ≤ 64)
    (hidn_lt : idn.toNat < 2 ^ k.bits) (hfopC : fop op k ftz = some (gc, idn))
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hgs : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    (h : (do
      let sk ← symSklansky gs xs
      let excl ← (List.range xs.size).mapM fun i =>
        if i == 0 then pure (.imm idn.toNat)
        else if ftz && (k == .float || k == .bfloat) then opq (.fflush k) sk[i - 1]!
        else pure sk[i - 1]!
      if !incl then pure excl.toArray
      else do
        let rsL ← (List.range xs.size).mapM fun i => gs excl.toArray[i]! xs[i]!
        pure rsL.toArray : SM (Array Arg)).run ss = .ok (rs, ss')) :
    k ≠ .double ∧ SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      ∃ rsC : Array UInt64, floatCol op k ftz (some incl) xsC = .ok (rsC, false) ∧
        rsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (rs[i]!.val e.V k.bits) = rsC[i]! := by
  obtain ⟨sk, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨excl, s2, h3, h4⟩ := sm_bind_ok h2
  obtain ⟨le1, hskSz, hsk⟩ := symSklansky_ok hgc_ap hgs h1
  let fz := ftz && (k == .float || k == .bfloat)
  obtain ⟨le2, hexclLen, hexcl⟩ := sm_mapM_ok h3
    (fun i a s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ j < xs.size, Int.u64 (xs[j]!.val e.V k.bits) = xsC[j]!) →
      Int.u64 (a.val e.V k.bits) =
        if i == 0 then idn
        else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v)
    (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
    (fun i hi s0 a s' hle0 hm => by
      have hi_lt : i < xs.size := List.mem_range.mp hi
      by_cases hi0 : (i == 0) = true
      · simp only [hi0, ↓reduceIte] at hm
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
        exact ⟨SLe.refl _, fun e _ _ _ _ => by simp only [hi0, ↓reduceIte]; exact u64_of_imm_lt hk64 idn hidn_lt e.V⟩
      · have hi0f : (i == 0) = false := by cases h0 : (i == 0) <;> simp_all
        have hi_pos : 0 < i := by cases i with | zero => simp at hi0f | succ _ => exact Nat.zero_lt_succ _
        simp only [hi0f, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hfz : (ftz && (k == .float || k == .bfloat)) = true
        · simp only [hfz, ↓reduceIte] at hm
          obtain ⟨hf, hob⟩ := sm_liftD_ok hm
          obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
          refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hge xsC hvSz hvEq => ?_⟩
          have hsk_res := hsk e (hge.mono (hle0.trans ⟨hs, fun x hx => hob ▸ hx⟩)) xsC hvSz hvEq
          have hv' := hv e.V e.m0 e.mf hge.1
          have heq := u64_opq_eq (o := .fflush k) hk64 hk64 hk64 hk64 hv'
          simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
          simp only [hi0f, Bool.false_eq_true, ↓reduceIte, fz, hfz]
          rw [heq, hsk_res.2.2 (i - 1) (by omega)]
        · have hfzf : (ftz && (k == .float || k == .bfloat)) = false := by
            cases h0 : (ftz && (k == .float || k == .bfloat)) <;> simp_all
          simp only [hfzf, Bool.false_eq_true, ↓reduceIte] at hm
          obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
          refine ⟨SLe.refl _, fun e hge xsC hvSz hvEq => ?_⟩
          have hsk_res := hsk e (hge.mono hle0) xsC hvSz hvEq
          simp only [hi0f, Bool.false_eq_true, ↓reduceIte, fz, hfzf]
          exact hsk_res.2.2 (i - 1) (by omega))
  have hexclSz : excl.toArray.size = xs.size := by simpa using hexclLen
  cases incl with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at h4
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
    refine ⟨hk, le1.trans le2, hexclSz, fun e hge xsC hvSz hvEq => ?_⟩
    have hsk_res := hsk e (hge.mono le2) xsC hvSz hvEq
    let exclC := (Array.range xsC.size).map fun i =>
      if i == 0 then idn
      else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v
    refine ⟨exclC, ?_, by simp [exclC, hvSz], fun i hi => ?_⟩
    · unfold floatCol; simp only [hfopC, hsk_res.2.1]; rfl
    · have h1i := hexcl i (by simp at hexclLen; omega) (by simp; exact hi) e hge xsC hvSz hvEq
      simp only [List.getElem_range] at h1i
      rw [getElem!_pos excl.toArray i (by omega), getElem!_pos exclC i (by simp [exclC, hvSz]; exact hi)]
      simpa [exclC, hvSz] using h1i
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨rsL, s3, h5, h6⟩ := sm_bind_ok h4
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h6
    obtain ⟨le3, hrsLen, hrs⟩ := sm_mapM_ok h5
      (fun i a s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
        (∀ j < xs.size, Int.u64 (xs[j]!.val e.V k.bits) = xsC[j]!) →
        let excl_i := if i == 0 then idn
          else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v
        Int.u64 (a.val e.V k.bits) = (gc excl_i xsC[i]!).bits)
      (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
      (fun i hi s0 a s' hle0 hm => by
        have hi_lt : i < xs.size := List.mem_range.mp hi
        obtain ⟨hle, hvr⟩ := hgs _ _ _ _ _ hm
        refine ⟨hle, fun e hge xsC hvSz hvEq => ?_⟩
        have h1i := hexcl i (by simp at hexclLen; omega) (by simp; exact hi_lt)
          e (hge.mono (hle0.trans hle)) xsC hvSz hvEq
        simp only [List.getElem_range] at h1i
        rw [hvr e hge, getElem!_pos excl.toArray i (by omega), List.getElem_toArray, h1i, hvEq i hi_lt])
    refine ⟨hk, (le1.trans le2).trans le3, by simpa using hrsLen, fun e hge xsC hvSz hvEq => ?_⟩
    have hsk_res := hsk e (hge.mono (le2.trans le3)) xsC hvSz hvEq
    let exclC := (Array.range xsC.size).map fun i =>
      if i == 0 then idn
      else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v
    let rsC0 := (Array.range xsC.size).map fun i => gc exclC[i]! xsC[i]!
    have hany : rsC0.any (·.approx) = false := by
      rw [Array.any_eq_false]
      intro i hi
      simp only [rsC0, Array.size_map, Array.size_range] at hi
      simp only [rsC0, Array.getElem_map, Array.getElem_range]
      simp [hgc_ap]
    refine ⟨rsC0.map (·.bits), ?_, by simp [rsC0, hvSz], fun i hi => ?_⟩
    · unfold floatCol
      simp only [hfopC, hsk_res.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, exclC, rsC0, hany, fz, pure, Except.pure]
    · have hri := hrs i (by simp at hrsLen; omega) (by simp; exact hi) e hge xsC hvSz hvEq
      simp only [List.getElem_range] at hri
      rw [getElem!_pos rsL.toArray i (by simp [hrsLen]; exact hi),
        getElem!_pos (rsC0.map (·.bits)) i (by simp [rsC0, hvSz]; exact hi)]
      simp only [List.getElem_toArray, Array.getElem_map, rsC0, Array.getElem_range]
      rw [getElem!_pos exclC i (by simp [exclC, hvSz]; exact hi)]
      simpa [exclC, hvSz] using hri

theorem symFloatCol_ok {op : RedOp} {k : FKind} {ftz : Bool} {scan : Option Bool}
    {xs rs : Array Arg} (hpow : ∃ m, xs.size = 2 ^ m) {ss ss' : SS}
    (h : (symFloatCol op k ftz scan xs).run ss = .ok (rs, ss')) :
    k ≠ .double ∧ SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      ∃ rsC : Array UInt64, floatCol op k ftz scan xsC = .ok (rsC, false) ∧
        rsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (rs[i]!.val e.V k.bits) = rsC[i]! := by
  unfold symFloatCol at h
  cases hkd : (k == .double) with
  | true =>
    simp only [hkd, ↓reduceIte] at h
    obtain ⟨_, _, h1, _⟩ := sm_bind_ok h
    exact (sm_unsup_ok h1).elim
  | false =>
    simp only [hkd, Bool.false_eq_true, ↓reduceIte] at h
    have hk : k ≠ .double := by intro he; rw [he] at hkd; simp at hkd
    have hk64 : k.bits ≤ 64 := fkind_bits_le k
    cases hfop : symFop op k ftz with
    | none => rw [hfop] at h; exact (sm_unsup_ok h).elim
    | some p =>
      obtain ⟨gs, idn⟩ := p
      rw [hfop] at h; dsimp only at h
      obtain ⟨hidn_lt, gc, hfopC, hgc_ap, hgs⟩ := symFop_ok hk hfop
      cases scan with
      | none =>
        cases op with
        | min => exact symFloatCol_minmax_ok hk hkd hk64 hidn_lt hfopC (.inl rfl) hgs h
        | max => exact symFloatCol_minmax_ok hk hkd hk64 hidn_lt hfopC (.inr rfl) hgs h
        | sum | product | and | or | xor =>
          exact symFloatCol_butterfly_ok hpow hk hfopC hgc_ap ⟨by decide, by decide⟩ hgs h
      | some incl =>
        exact symFloatCol_scan_ok hk hk64 hidn_lt hfopC hgc_ap hgs h

/-! ## `symColumn` and `symReduceGroup` -/

private theorem forIn_range_except {α : Type} (n : Nat) (f : Nat → α → R α) (a : α) :
    (forIn [0:n] a fun i acc => do pure (.yield (← f i acc))) =
      (List.range n).foldlM (fun acc i => f i acc) a := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := R) (r := [0:n]) (init := a)
    (f := fun i acc => do pure (.yield (← f i acc)))
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  rw [h, ← List.range_eq_range']
  have aux : ∀ (l : List Nat) (acc : α),
      (forIn (m := R) l acc fun i acc => do pure (.yield (← f i acc))) =
        l.foldlM (fun acc i => f i acc) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro acc
      simp only [List.forIn_cons, List.foldlM_cons, bind, Except.bind]
      cases f x acc with
      | error e => rfl
      | ok acc' => exact ih acc'
  exact aux (List.range n) a

private theorem forIn_range_except_eq {α : Type} (n : Nat)
    (g : Nat → α → R (ForInStep α)) (f : Nat → α → R α) (a : α)
    (h : ∀ i acc, g i acc = (f i acc >>= fun a' => pure (.yield a'))) :
    forIn (m := R) [0:n] a g = (List.range n).foldlM (fun acc i => f i acc) a := by
  rw [← forIn_range_except]
  congr 1; funext i acc; exact h i acc

private theorem forIn_list_except {α β : Type} (l : List α) (f : α → β → R β) (b : β) :
    (forIn (m := R) l b fun x acc => do pure (.yield (← f x acc))) =
      l.foldlM (fun acc x => f x acc) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forIn_cons, List.foldlM_cons, bind, Except.bind]
    cases f x b with
    | error e => rfl
    | ok b' => exact ih b'

theorem symColumn_ok {op : RedOp} {s ftz : Bool} {scan : Option Bool} {t : Ty}
    {xs : Array (Option SV)} (hpow : ∃ m, xs.size = 2 ^ m) {rs : Array SV} {ss ss' : SS}
    (h : (symColumn op s ftz scan t xs).run ss = .ok (rs, ss')) :
    SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array (Option Val), xsC.size = xs.size →
      (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
      ∃ resC : Array (Val × Bool), column op s ftz scan t xsC = .ok resC ∧
        resC.size = xs.size ∧
        ∀ i < xs.size, SVOK e.V rs[i]! resC[i]!.1 ∧ resC[i]!.2 = false := by
  have hpos : 0 < xs.size := by obtain ⟨m, hm⟩ := hpow; rw [hm]; exact Nat.two_pow_pos m
  unfold symColumn at h
  cases t with
  | int w =>
    dsimp only at h
    cases hokw : okW w with
    | false =>
      simp only [hokw, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
    | true =>
      simp only [hokw, ↓reduceIte, bind, pure_bind] at h
      have hokw' := hokw
      simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
      obtain ⟨hw0, hw64⟩ := hokw'
      let idn := identInt op s w
      have hidn_lt : idn.toNat < 2 ^ w := identInt_lt op s hw0 hw64
      obtain ⟨bs, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨le1, hbsLen, hbs⟩ := sm_mapM_ok h1
        (fun opt a _ => ∀ (e : SEnv) (oc : Option Val), OptSVOK e.V opt oc →
          (oc = none ∧ a = .imm idn.toNat) ∨
          (∃ b, oc = some (.int w b) ∧ Int.u64 (a.val e.V w) = b))
        (fun _ _ _ _ hp _ => hp)
        (fun opt _ s0 a s' _ hm => by
          cases opt with
          | none =>
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
            refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
            cases oc with | none => exact .inl ⟨rfl, rfl⟩ | some _ => exact hoc.elim
          | some sv =>
            cases sv with
            | int w' a' =>
              dsimp only at hm
              cases hweq : (w' == w) with
              | false =>
                simp only [hweq, Bool.false_eq_true, ↓reduceIte] at hm
                obtain ⟨_, _, h1', _⟩ := sm_bind_ok hm; exact (sm_unsup_ok h1').elim
              | true =>
                simp only [hweq, ↓reduceIte, bind, pure_bind] at hm
                have hw' : w' = w := beq_iff_eq.mp hweq; subst hw'
                obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
                refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                cases oc with
                | none => exact hoc.elim
                | some vc =>
                  have hvc : vc = .int w' (Int.u64 (Arg.val e.V w' a)) := hoc
                  exact .inr ⟨_, congrArg some hvc, rfl⟩
            | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hm).elim)
      have hbsLen' : bs.length = xs.size := by simpa using hbsLen
      -- Prove the concrete column loop fills `bsC` matching `bs` with `poisonAt = none`, `undefAt = none`
      have hcol_loop : ∀ (e : SEnv) (xsC : Array (Option Val)), xsC.size = xs.size →
          (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
          ∃ bsC : Array UInt64,
            (List.range xsC.size).foldlM (fun (st : Array UInt64 × Option Nat × Option Nat) i =>
              match xsC[i]! with
              | none => (pure st : R _)
              | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
              | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
              | some (.int w' b) =>
                if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
                else throw (.unsupported "SIMD reduction of mixed widths")
              | some _ => throw (.unsupported "SIMD reduction operand"))
              (Array.replicate xsC.size idn, none, none) =
              Except.ok (bsC, none, none) ∧
            bsC.size = xs.size ∧
            ∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]! := by
        intro e xsC hxSz hxOK
        have hstep_ok : ∀ i < xs.size,
            (xsC[i]! = none ∧ Int.u64 (bs[i]!.val e.V w) = idn) ∨
            (∃ b, xsC[i]! = some (.int w b) ∧ Int.u64 (bs[i]!.val e.V w) = b) := by
          intro i hi
          have hbi := hbs i (by omega) (by simp; exact hi) e xsC[i]!
            (by rw [Array.getElem_toList, ← getElem!_pos xs i hi]; exact hxOK i hi)
          rw [← getElem!_pos bs i (by omega)] at hbi
          rcases hbi with ⟨hn, ha⟩ | ⟨b, hsc, hb⟩
          · exact .inl ⟨hn, by rw [ha]; exact u64_of_imm_lt hw64 idn hidn_lt e.V⟩
          · exact .inr ⟨b, hsc, hb⟩
        let stepF (i : Nat) (st : Array UInt64 × Option Nat × Option Nat) :
            R (Array UInt64 × Option Nat × Option Nat) :=
          match xsC[i]! with
          | none => pure st
          | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
          | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
          | some (.int w' b) =>
            if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
            else throw (.unsupported "SIMD reduction of mixed widths")
          | some _ => throw (.unsupported "SIMD reduction operand")
        have hind : ∀ k0 ≤ xs.size,
            ∃ bsC : Array UInt64,
              (List.range k0).foldlM (fun st i => stepF i st) (Array.replicate xs.size idn, none, none) =
                .ok (bsC, none, none) ∧
              bsC.size = xs.size ∧
              (∀ i < k0, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) ∧
              (∀ i, k0 ≤ i → i < xs.size → bsC[i]! = idn) := by
          intro k0; induction k0 with
          | zero =>
            intro _
            exact ⟨Array.replicate xs.size idn, rfl, by simp,
              fun _ h => absurd h (Nat.not_lt_zero _),
              fun i _ hi => by rw [getElem!_pos _ i (by simp; exact hi)]; simp⟩
          | succ k0 ih =>
            intro hk0
            obtain ⟨bs1, h1', hsz1, heq1, htail1⟩ := ih (by omega)
            rw [List.range_succ, List.foldlM_append, h1']
            simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
            rcases hstep_ok k0 (by omega) with ⟨hn, hbk⟩ | ⟨b, hsc, hbk⟩
            · refine ⟨bs1, by simp [stepF, hn, pure, Except.pure], hsz1, fun i hi => ?_,
                fun i hge' hi => htail1 i (by omega) hi⟩
              by_cases hik : i = k0
              · rw [hik, htail1 k0 (Nat.le_refl _) (by omega), hbk]
              · exact heq1 i (by omega)
            · refine ⟨bs1.set! k0 b, by simp [stepF, hsc, pure, Except.pure],
                by rw [Array.set!, Array.size_setIfInBounds, hsz1], fun i hi => ?_, fun i hge' hi => ?_⟩
              · have hi' : i < (bs1.set! k0 b).size := by rw [Array.set!, Array.size_setIfInBounds, hsz1]; omega
                rw [getElem!_pos (bs1.set! k0 b) i hi']
                by_cases hik : i = k0
                · subst hik; simp only [Array.set!, Array.getElem_setIfInBounds_self]; exact hbk
                · have hne : k0 ≠ i := fun h => hik h.symm
                  rw [show (bs1.set! k0 b)[i]'hi' = bs1[i]'(by omega) by
                    simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : i < bs1.size) hne]]
                  rw [← getElem!_pos bs1 i (by omega)]
                  exact heq1 i (by omega)
              · have hi' : i < (bs1.set! k0 b).size := by rw [Array.set!, Array.size_setIfInBounds, hsz1]; omega
                have hne : k0 ≠ i := by omega
                rw [getElem!_pos (bs1.set! k0 b) i hi',
                  show (bs1.set! k0 b)[i]'hi' = bs1[i]'(by omega) by
                    simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : i < bs1.size) hne],
                  ← getElem!_pos bs1 i (by omega)]
                exact htail1 i (by omega) hi
        obtain ⟨bsC, hfoldC, hbsCSz, hbsCEq, _⟩ := hind xs.size (Nat.le_refl _)
        exact ⟨bsC, hxSz ▸ hfoldC, hbsCSz, hbsCEq⟩
      cases scan with
      | none =>
        obtain ⟨r, s0, hr, hp0⟩ := sm_bind_ok h2
        obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
        obtain ⟨hrsa, hs2⟩ := sm_pure_ok hp1
        rw [hrsa, hs2] at hp2
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
        have hfold := sm_foldlM_ok (f := symRedInt op s w) bs
          (fun done acc ss0 => ∀ e, Good e ss0 → ∀ bsC : Array UInt64, bsC.size = xs.size →
            (∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) →
            Int.u64 (acc.val e.V w) = (bsC.toList.take done.length).foldl (redInt op s w) idn)
          (fun done x rest acc ss0 acc1 s1 hdone hinv hst => by
            obtain ⟨hle, hvr⟩ := symRedInt_ok hw0 hw64 hst
            refine ⟨hle, fun e hge bsC hbSz hbEq => ?_⟩
            have hlen : done.length < xs.size := by
              have := congrArg List.length hdone; simp at this; omega
            have hx_eq : x = bs[done.length]! := by
              have := congrArg (fun l => l[done.length]?) hdone
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at this
              rw [List.getElem?_eq_getElem (by omega)] at this
              rw [getElem!_pos bs done.length (by omega)]
              exact Option.some.inj this
            have htake : bsC.toList.take (done.length + 1) = bsC.toList.take done.length ++ [bsC[done.length]!] := by
              rw [List.take_add_one, getElem!_pos bsC done.length (by omega)]
              simp [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : done.length < bsC.size)]
            simp only [List.length_append, List.length_cons, List.length_nil]
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hvr e hge,
              hinv e (hge.mono hle) bsC hbSz hbEq, hx_eq, hbEq done.length hlen])
          bs [] (.imm idn.toNat) s1 r ss' rfl
          (fun e _ _ _ _ => u64_of_imm_lt hw64 idn hidn_lt e.V) hr
        obtain ⟨le2, hres⟩ := hfold
        refine ⟨le1.trans le2, by simp, fun e hge xsC hxSz hxOK => ?_⟩
        obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
        have hr_eq : Int.u64 (r.val e.V w) = bsC.foldl (redInt op s w) idn := by
          have h1' := hres e hge bsC hbsCSz hbsCEq
          simp only [List.nil_append] at h1'
          have htake : bsC.toList.take bs.length = bsC.toList := by
            rw [List.take_of_length_le]; simp [hbsCSz, hbsLen']
          rw [htake] at h1'
          rcases bsC with ⟨lC⟩; simpa [List.foldl_toArray'] using h1'
        let resC := (Array.range xsC.size).map fun i =>
          (Val.int w (Array.replicate xsC.size (bsC.foldl (redInt op s w) idn))[i]!, false)
        refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
        · unfold column
          simp only [bind, Except.bind, pure, Except.pure, idn]
          rw [forIn_range_except_eq (f := fun i (st : Array UInt64 × Option Nat × Option Nat) =>
            match xsC[i]! with
            | none => pure st
            | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
            | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
            | some (.int w' b) =>
              if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
              else throw (.unsupported "SIMD reduction of mixed widths")
            | some _ => throw (.unsupported "SIMD reduction operand"))]
          · rw [hloopC]
            simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
              Bool.false_or, resC]
            rfl
          · intro i st; rcases st with ⟨b0, p0, u0⟩
            cases xsC[i]! with
            | none => rfl
            | some v => cases v with
              | int w' b => by_cases hw' : w' = w <;>
                  simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
              | poison _ | undef _ | wide _ _ | flt _ _ | ptr _ _ | vec _ | agg _ =>
                simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
          simp only [Array.getElem_map, Array.getElem_replicate, resC, Array.getElem_range]
          rw [getElem!_pos _ i (by simp [hxSz]; exact hi)]
          simp only [Array.getElem_replicate]
          exact ⟨congrArg (Val.int w) hr_eq.symm, trivial⟩
      | some incl =>
        obtain ⟨incls, s0, hinc, hp0⟩ := sm_bind_ok h2
        have hfold := sm_foldlM_ok bs
          (fun done acc ss0 => acc.size = done.length ∧
            ∀ e, Good e ss0 → ∀ bsC : Array UInt64, bsC.size = xs.size →
              (∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) →
              let inclC := (bsC.toList.take done.length).foldl
                (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
              inclC.size = done.length ∧
              ∀ i < done.length, Int.u64 (acc[i]!.val e.V w) = inclC[i]!)
          (fun done x rest acc ss0 acc1 s1 hdone hinv hst => by
            obtain ⟨haccSz, hprev⟩ := hinv
            obtain ⟨gval, s', hg, hpu⟩ := sm_bind_ok hst
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hpu
            obtain ⟨hle, hvr⟩ := symRedInt_ok hw0 hw64 hg
            refine ⟨hle, by simp [haccSz], fun e hge bsC hbSz hbEq => ?_⟩
            have hlen : done.length < xs.size := by
              have := congrArg List.length hdone; simp at this; omega
            have hx_eq : x = bs[done.length]! := by
              have := congrArg (fun l => l[done.length]?) hdone
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at this
              rw [List.getElem?_eq_getElem (by omega)] at this
              rw [getElem!_pos bs done.length (by omega)]
              exact Option.some.inj this
            have htake : bsC.toList.take (done.length + 1) = bsC.toList.take done.length ++ [bsC[done.length]!] := by
              rw [List.take_add_one, getElem!_pos bsC done.length (by omega)]
              simp [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : done.length < bsC.size)]
            obtain ⟨hiSz, hiEq⟩ := hprev e (hge.mono hle) bsC hbSz hbEq
            simp only [List.length_append, List.length_cons, List.length_nil]
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
            generalize hinclC : (bsC.toList.take done.length).foldl _ #[] = inclC at hiSz hiEq ⊢
            refine ⟨by simp [hiSz], fun i hi => ?_⟩
            have hback : Int.u64 ((acc.back?.getD (.imm idn.toNat)).val e.V w) = inclC.back?.getD idn := by
              cases hdl : done.length with
              | zero =>
                have h1' : acc.size = 0 := by omega
                have h2' : inclC.size = 0 := by omega
                simp [Array.back?, h1', h2']
                exact u64_of_imm_lt hw64 idn hidn_lt e.V
              | succ m =>
                have ha : acc.back? = some acc[m]! := by
                  rw [Array.back?, Array.getElem?_eq_getElem (by omega), getElem!_pos acc m (by omega)]
                  simp [haccSz, hdl]
                have hc : inclC.back? = some inclC[m]! := by
                  rw [Array.back?, Array.getElem?_eq_getElem (by omega), getElem!_pos inclC m (by omega)]
                  simp [hiSz, hdl]
                rw [ha, hc]; simp only [Option.getD_some]
                exact hiEq m (by omega)
            rw [getElem!_pos _ i (by simp [haccSz]; exact hi),
              getElem!_pos _ i (by simp [hiSz]; exact hi)]
            by_cases hik : i = done.length
            · subst hik
              have ha' : (acc.push gval)[done.length]'(by simp [haccSz]) = gval := by
                have := @Array.getElem_push_eq _ acc gval
                simpa [haccSz] using this
              have hc' : (inclC.push (redInt op s w (inclC.back?.getD idn) bsC[done.length]!))[done.length]'(by simp [hiSz]) =
                  redInt op s w (inclC.back?.getD idn) bsC[done.length]! := by
                have := @Array.getElem_push_eq _ inclC (redInt op s w (inclC.back?.getD idn) bsC[done.length]!)
                simpa [hiSz] using this
              rw [ha', hc', hvr e hge, hback, hx_eq, hbEq done.length hlen]
            · have hi_lt : i < done.length := by omega
              rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt (by omega),
                ← getElem!_pos acc i (by omega), ← getElem!_pos inclC i (by omega)]
              exact hiEq i hi_lt)
          bs [] #[] s1 incls s0 rfl
          ⟨rfl, fun _ _ _ _ _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩ hinc
        obtain ⟨le2, hincSz, hincRes⟩ := hfold
        simp only [List.nil_append] at hincSz
        cases incl with
        | true =>
          simp only [↓reduceIte] at hp0
          obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
          obtain ⟨hrsa, hs2⟩ := sm_pure_ok hp1
          rw [hrsa, hs2] at hp2
          obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
          refine ⟨le1.trans le2, by simp [hincSz, hbsLen'], fun e hge xsC hxSz hxOK => ?_⟩
          obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
          obtain ⟨hincCSz, hincCEq⟩ := hincRes e hge bsC hbsCSz hbsCEq
          simp only [List.nil_append] at hincCSz hincCEq
          have htake : bsC.toList.take bs.length = bsC.toList := by
            rw [List.take_of_length_le]; simp [hbsCSz, hbsLen']
          rw [htake] at hincCSz hincCEq
          have hfold_arr : bsC.toList.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[] =
              bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[] := by
            rcases bsC with ⟨lC⟩; simp [List.foldl_toArray']
          rw [hfold_arr] at hincCSz hincCEq
          let inclC := bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
          let resC := (Array.range xsC.size).map fun i => (Val.int w inclC[i]!, false)
          refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
          · unfold column; simp only [bind, Except.bind, pure, Except.pure, idn]
            rw [forIn_range_except_eq (f := fun i (st : Array UInt64 × Option Nat × Option Nat) =>
              match xsC[i]! with
              | none => pure st
              | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
              | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
              | some (.int w' b) =>
                if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
                else throw (.unsupported "SIMD reduction of mixed widths")
              | some _ => throw (.unsupported "SIMD reduction operand"))]
            · rw [hloopC]
              simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
                Bool.false_or, resC, inclC]
              rfl
            · intro i st; rcases st with ⟨b0, p0, u0⟩
              cases xsC[i]! with
              | none => rfl
              | some v => cases v with
                | int w' b => by_cases hw' : w' = w <;>
                    simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
                | poison _ | undef _ | wide _ _ | flt _ _ | ptr _ _ | vec _ | agg _ =>
                  simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          · rw [getElem!_pos _ i (by simp [hincSz, hbsLen']; exact hi),
              getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
            simp only [Array.getElem_map, resC, Array.getElem_range]
            rw [← getElem!_pos incls i (by omega)]
            exact ⟨congrArg (Val.int w) (hincCEq i (by omega)).symm, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hp0
          obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
          obtain ⟨hrsa, hs2⟩ := sm_pure_ok hp1
          rw [hrsa, hs2] at hp2
          obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
          refine ⟨le1.trans le2, by simp, fun e hge xsC hxSz hxOK => ?_⟩
          obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
          obtain ⟨hincCSz, hincCEq⟩ := hincRes e hge bsC hbsCSz hbsCEq
          simp only [List.nil_append] at hincCSz hincCEq
          have htake : bsC.toList.take bs.length = bsC.toList := by
            rw [List.take_of_length_le]; simp [hbsCSz, hbsLen']
          rw [htake] at hincCSz hincCEq
          have hfold_arr : bsC.toList.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[] =
              bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[] := by
            rcases bsC with ⟨lC⟩; simp [List.foldl_toArray']
          rw [hfold_arr] at hincCSz hincCEq
          let inclC := bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
          let exclC := (Array.range xsC.size).map fun i => if i == 0 then idn else inclC[i - 1]!
          let resC := (Array.range xsC.size).map fun i => (Val.int w exclC[i]!, false)
          refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
          · unfold column; simp only [bind, Except.bind, pure, Except.pure, idn]
            rw [forIn_range_except_eq (f := fun i (st : Array UInt64 × Option Nat × Option Nat) =>
              match xsC[i]! with
              | none => pure st
              | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
              | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
              | some (.int w' b) =>
                if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
                else throw (.unsupported "SIMD reduction of mixed widths")
              | some _ => throw (.unsupported "SIMD reduction operand"))]
            · rw [hloopC]
              simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
                Bool.false_or, resC, exclC, inclC]
              rfl
            · intro i st; rcases st with ⟨b0, p0, u0⟩
              cases xsC[i]! with
              | none => rfl
              | some v => cases v with
                | int w' b => by_cases hw' : w' = w <;>
                    simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
                | poison _ | undef _ | wide _ _ | flt _ _ | ptr _ _ | vec _ | agg _ =>
                  simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
            simp only [Array.getElem_map, Array.getElem_range, resC]
            rw [getElem!_pos exclC i (by simp [exclC, hxSz]; exact hi)]
            simp only [exclC, Array.getElem_map, Array.getElem_range]
            cases i with
            | zero =>
              simp only [beq_self_eq_true, ↓reduceIte]
              exact ⟨congrArg (Val.int w) (u64_of_imm_lt hw64 idn hidn_lt e.V).symm, trivial⟩
            | succ i' =>
              simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
              exact ⟨congrArg (Val.int w) (hincCEq i' (by omega)).symm, trivial⟩
  | float k =>
    dsimp only at h
    cases hkd : (k == .double) with
    | true =>
      simp only [hkd, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
    | false =>
      simp only [hkd, Bool.false_eq_true, ↓reduceIte, bind, pure_bind] at h
      have hk : k ≠ .double := by intro he; rw [he] at hkd; simp at hkd
      have hk64 : k.bits ≤ 64 := fkind_bits_le k
      cases hfop : symFop op k ftz with
      | none => rw [hfop] at h; exact (sm_unsup_ok h).elim
      | some p =>
        obtain ⟨gs, idn⟩ := p
        rw [hfop] at h; dsimp only at h
        obtain ⟨hidn_lt, gc, hfopC, _, _⟩ := symFop_ok hk hfop
        obtain ⟨bs, s1, h1, h2⟩ := sm_bind_ok h
        obtain ⟨rsA, s2, h3, h4⟩ := sm_bind_ok h2
        obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
        obtain ⟨le1, hbsLen, hbs⟩ := sm_mapM_ok h1
          (fun opt a _ => ∀ (e : SEnv) (oc : Option Val), OptSVOK e.V opt oc →
            (oc = none ∧ a = .imm idn.toNat) ∨
            (∃ b, oc = some (.flt k b) ∧ Int.u64 (a.val e.V k.bits) = b))
          (fun _ _ _ _ hp _ => hp)
          (fun opt _ s0 a s' _ hm => by
            cases opt with
            | none =>
              obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
              refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
              cases oc with | none => exact .inl ⟨rfl, rfl⟩ | some _ => exact hoc.elim
            | some sv =>
              cases sv with
              | flt k' a' =>
                dsimp only at hm
                cases hkeq : (k' == k) with
                | false =>
                  simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hm
                  obtain ⟨_, _, h1', _⟩ := sm_bind_ok hm; exact (sm_unsup_ok h1').elim
                | true =>
                  simp only [hkeq, ↓reduceIte, bind, pure_bind] at hm
                  cases fkind_beq hkeq
                  obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
                  refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                  cases oc with
                  | none => exact hoc.elim
                  | some vc =>
                    have hvc : vc = .flt k (Int.u64 (Arg.val e.V k.bits a)) := hoc
                    exact .inr ⟨_, congrArg some hvc, rfl⟩
              | int _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hm).elim)
        have hbsLen' : bs.length = xs.size := by simpa using hbsLen
        obtain ⟨_, le2, hrsSz, hfc⟩ := symFloatCol_ok
          (by obtain ⟨m, hm⟩ := hpow; exact ⟨m, by simp [hbsLen', hm]⟩) h3
        refine ⟨le1.trans le2, by simp [hrsSz, hbsLen'], fun e hge xsC hxSz hxOK => ?_⟩
        -- Build concrete `bsC` matching `bs.toArray`
        have hstep_ok : ∀ i < xs.size,
            (xsC[i]! = none ∧ Int.u64 (bs[i]!.val e.V k.bits) = idn) ∨
            (∃ b, xsC[i]! = some (.flt k b) ∧ Int.u64 (bs[i]!.val e.V k.bits) = b) := by
          intro i hi
          have hbi := hbs i (by omega) (by simp; exact hi) e xsC[i]!
            (by rw [Array.getElem_toList, ← getElem!_pos xs i hi]; exact hxOK i hi)
          rw [← getElem!_pos bs i (by omega)] at hbi
          rcases hbi with ⟨hn, ha⟩ | ⟨b, hsc, hb⟩
          · exact .inl ⟨hn, by rw [ha]; exact u64_of_imm_lt hk64 idn hidn_lt e.V⟩
          · exact .inr ⟨b, hsc, hb⟩
        let stepF (i : Nat) (st : Array UInt64 × Option Nat × Option Nat) :
            R (Array UInt64 × Option Nat × Option Nat) :=
          match xsC[i]! with
          | none => pure st
          | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
          | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
          | some (.flt k' b) =>
            if k' == k then pure (st.1.set! i b, st.2.1, st.2.2)
            else throw (.unsupported "SIMD reduction of mixed formats")
          | some _ => throw (.unsupported "SIMD reduction operand")
        have hind : ∀ k0 ≤ xs.size,
            ∃ bsC : Array UInt64,
              (List.range k0).foldlM (fun st i => stepF i st) (Array.replicate xs.size idn, none, none) =
                .ok (bsC, none, none) ∧
              bsC.size = xs.size ∧
              (∀ i < k0, Int.u64 (bs[i]!.val e.V k.bits) = bsC[i]!) ∧
              (∀ i, k0 ≤ i → i < xs.size → bsC[i]! = idn) := by
          intro k0; induction k0 with
          | zero =>
            intro _
            exact ⟨Array.replicate xs.size idn, rfl, by simp,
              fun _ h => absurd h (Nat.not_lt_zero _),
              fun i _ hi => by rw [getElem!_pos _ i (by simp; exact hi)]; simp⟩
          | succ k0 ih =>
            intro hk0
            obtain ⟨bs1, h1', hsz1, heq1, htail1⟩ := ih (by omega)
            rw [List.range_succ, List.foldlM_append, h1']
            simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
            rcases hstep_ok k0 (by omega) with ⟨hn, hbk⟩ | ⟨b, hsc, hbk⟩
            · refine ⟨bs1, by simp [stepF, hn, pure, Except.pure], hsz1, fun i hi => ?_,
                fun i hge' hi => htail1 i (by omega) hi⟩
              by_cases hik : i = k0
              · rw [hik, htail1 k0 (Nat.le_refl _) (by omega), hbk]
              · exact heq1 i (by omega)
            · have hkrefl : (k == k) = true := by cases k <;> rfl
              refine ⟨bs1.set! k0 b, by simp [stepF, hsc, hkrefl, pure, Except.pure],
                by rw [Array.set!, Array.size_setIfInBounds, hsz1], fun i hi => ?_, fun i hge' hi => ?_⟩
              · have hi' : i < (bs1.set! k0 b).size := by rw [Array.set!, Array.size_setIfInBounds, hsz1]; omega
                rw [getElem!_pos (bs1.set! k0 b) i hi']
                by_cases hik : i = k0
                · subst hik; simp only [Array.set!, Array.getElem_setIfInBounds_self]; exact hbk
                · have hne : k0 ≠ i := fun h => hik h.symm
                  rw [show (bs1.set! k0 b)[i]'hi' = bs1[i]'(by omega) by
                    simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : i < bs1.size) hne]]
                  rw [← getElem!_pos bs1 i (by omega)]
                  exact heq1 i (by omega)
              · have hi' : i < (bs1.set! k0 b).size := by rw [Array.set!, Array.size_setIfInBounds, hsz1]; omega
                have hne : k0 ≠ i := by omega
                rw [getElem!_pos (bs1.set! k0 b) i hi',
                  show (bs1.set! k0 b)[i]'hi' = bs1[i]'(by omega) by
                    simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : i < bs1.size) hne],
                  ← getElem!_pos bs1 i (by omega)]
                exact htail1 i (by omega) hi
        obtain ⟨bsC, hfoldC, hbsCSz, hbsCEq, _⟩ := hind xs.size (Nat.le_refl _)
        obtain ⟨rsC, hfcC, hrsCSz, hrsCEq⟩ := hfc e hge bsC (by simp [hbsCSz, hbsLen']) (fun i hi => by
          have hi' : i < xs.size := by simp [hbsLen'] at hi; exact hi
          rw [getElem!_pos bs.toArray i hi, List.getElem_toArray, ← getElem!_pos bs i (by omega)]
          exact hbsCEq i hi')
        let resC := (Array.range xsC.size).map fun i => (Val.flt k rsC[i]!, false)
        refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
        · unfold column
          simp only [hfopC, bind, Except.bind, pure, Except.pure]
          rw [forIn_range_except_eq (f := stepF)]
          · rw [hxSz, hfoldC]
            simp only [bind, Except.bind, hfcC, pure, Except.pure]
            simp [resC, hxSz]
          · intro i st; rcases st with ⟨b0, p0, u0⟩
            dsimp only [stepF]
            cases xsC[i]! with
            | none => simp [bind, Except.bind, pure, Except.pure]
            | some v => cases v with
              | flt k' b => by_cases hk' : (k' == k) = true <;>
                  simp [hk', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
              | poison _ | undef _ | int _ _ | wide _ _ | ptr _ _ | vec _ | agg _ =>
                simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · rw [getElem!_pos _ i (by simp [hrsSz, hbsLen']; exact hi),
            getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
          simp only [Array.getElem_map, resC, Array.getElem_range]
          have := hrsCEq i (by simp [hbsLen']; exact hi)
          rw [getElem!_pos rsA i (by simp [hrsSz, hbsLen']; exact hi)] at this
          exact ⟨congrArg (Val.flt k) this.symm, trivial⟩
  | void | ptr _ _ | vec _ _ | arr _ _ | struct _ _ | label | metadata | named _ | func _ _ =>
    exact (sm_unsup_ok h).elim

private theorem findSome_agree {V : Nat → PBV} {xs : Array (Option SV)} {xsC : Array (Option Val)}
    (hsz : xs.size = xsC.size) (hok : ∀ i < xs.size, OptSVOK V xs[i]! xsC[i]!) :
    match xs.find? Option.isSome, xsC.find? Option.isSome with
    | none, none => True
    | some a, some b => OptSVOK V a b
    | _, _ => False := by
  have aux : ∀ (l1 : List (Option SV)) (l2 : List (Option Val)),
      l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), OptSVOK V l1[i] l2[i]) →
      match l1.find? Option.isSome, l2.find? Option.isSome with
      | none, none => True
      | some a, some b => OptSVOK V a b
      | _, _ => False := by
    intro l1; induction l1 with
    | nil =>
      intro l2 hl _
      cases l2 with | nil => trivial | cons _ _ => simp at hl
    | cons a l1 ih =>
      intro l2 hl hall
      cases l2 with
      | nil => simp at hl
      | cons b l2 =>
        have h0 := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        cases a with
        | none =>
          cases b with
          | none =>
            simp only [List.find?_cons, Option.isSome]
            exact ih l2 (Nat.succ.inj hl) fun i h1 h2 =>
              hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
          | some _ => exact h0.elim
        | some s =>
          cases b with
          | none => exact h0.elim
          | some v =>
            simp only [List.find?_cons, Option.isSome]
            exact h0
  rcases xs with ⟨l1⟩; rcases xsC with ⟨l2⟩
  simp only [List.find?_toArray]
  exact aux l1 l2 (by simpa using hsz) fun i h1 h2 => by
    have := hok i (by simpa using h1)
    rwa [getElem!_pos l1.toArray i (by simpa using h1), getElem!_pos l2.toArray i (by simpa using h2)] at this

theorem symReduceGroup_ok {op : RedOp} {s ftz : Bool} {scan : Option Bool}
    {xs : Array (Option SV)} (hpow : ∃ m, xs.size = 2 ^ m) {rs : Array SV} {ss ss' : SS}
    (h : (symReduceGroup op s ftz scan xs).run ss = .ok (rs, ss')) :
    SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array (Option Val), xsC.size = xs.size →
      (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
      ∃ resC : Array Out, reduceGroup op s ftz scan xsC = .ok resC ∧
        resC.size = xs.size ∧
        ∀ i < xs.size, SVOK e.V rs[i]! resC[i]!.val ∧
          resC[i]!.inactive = false ∧ resC[i]!.approx = false := by
  unfold symReduceGroup at h
  cases hf : xs.find? Option.isSome with
  | none => rw [hf] at h; exact (sm_unsup_ok h).elim
  | some opt0 =>
    cases opt0 with
    | none => rw [hf] at h; exact (sm_unsup_ok h).elim
    | some v0 =>
      rw [hf] at h; dsimp only at h
      cases v0 with
      | vec es0 =>
        dsimp only at h
        by_cases hnpos : es0.length > 0
        · simp only [hnpos, ↓reduceIte, bind, pure_bind] at h
          obtain ⟨cols, s1, h1, h2⟩ := sm_bind_ok h
          obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
          obtain ⟨le1, hcolsLen, hcols⟩ := sm_mapM_ok h1
            (fun el colRes ss0 => colRes.size = xs.size ∧
              ∀ (e : SEnv), Good e ss0 → ∀ xsC : Array (Option Val), xsC.size = xs.size →
                (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
                ∀ vs0 : Array Val, SVsOK e.V es0 vs0.toList →
                ∃ colC : Array (Option Val),
                  (xsC.mapM fun
                    | none => (pure none : R (Option Val))
                    | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                        else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                    | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = Except.ok colC ∧
                  ∃ t, leafTy vs0[el]! = some t ∧
                  ∃ resC : Array (Val × Bool), column op s ftz scan t colC = Except.ok resC ∧
                    resC.size = xs.size ∧
                    ∀ i < xs.size, SVOK e.V colRes[i]! resC[i]!.1 ∧ resC[i]!.2 = false)
            (fun _ _ _ _ hp hle => ⟨hp.1, fun e hge => hp.2 e (hge.mono hle)⟩)
            (fun el hel s0 colRes s' _ hm => by
              have hel_lt : el < es0.length := List.mem_range.mp hel
              obtain ⟨colL, sA, hA, hB⟩ := sm_bind_ok hm
              obtain ⟨leA, hcolLen, hcolMap⟩ := sm_mapM_ok hA
                (fun opt res _ => ∀ (e : SEnv) (oc : Option Val), OptSVOK e.V opt oc →
                  ∃ rC : Option Val,
                    (match oc with
                      | none => (pure none : R (Option Val))
                      | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                          else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                      | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = Except.ok rC ∧
                    OptSVOK e.V res rC)
                (fun _ _ _ _ hp _ => hp)
                (fun opt _ sX res sY _ hopt => by
                  cases opt with
                  | none =>
                    obtain ⟨rfl, rfl⟩ := sm_pure_ok hopt
                    refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                    cases oc with
                    | none => exact ⟨none, rfl, trivial⟩
                    | some _ => exact hoc.elim
                  | some sv =>
                    cases sv with
                    | vec es =>
                      dsimp only at hopt
                      cases hsz : (es.length == es0.length) with
                      | false => simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hopt; exact (sm_unsup_ok hopt).elim
                      | true =>
                        simp only [hsz, ↓reduceIte] at hopt
                        have hesLen : es.length = es0.length := beq_iff_eq.mp hsz
                        obtain ⟨rfl, rfl⟩ := sm_pure_ok hopt
                        refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                        cases oc with
                        | none => exact hoc.elim
                        | some vc =>
                          cases vc with
                          | vec ves =>
                            have hvesSz : ves.size = es0.length := by
                              have := SVsOK.length hoc; simp at this; omega
                            refine ⟨some ves[el]!, by simp [hvesSz, pure, Except.pure], ?_⟩
                            rw [getElem!_pos es el (by omega), getElem!_pos ves el (by omega)]
                            show SVOK e.V es[el] ves[el]
                            have := SVsOK.getElem hoc el (by omega) (by simp; omega)
                            simpa [Array.getElem_toList] using this
                          | _ => exact hoc.elim
                    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => exact (sm_unsup_ok hopt).elim)
              have hcolLen' : colL.length = xs.size := by simpa using hcolLen
              cases ht : svLeafTy es0[el]! with
              | none => rw [ht] at hB; exact (sm_unsup_ok hB).elim
              | some t =>
                rw [ht] at hB; dsimp only at hB
                obtain ⟨leB, hresSz, hcolOK⟩ := symColumn_ok
                  (by obtain ⟨m, hm⟩ := hpow; exact ⟨m, by simp [hcolLen', hm]⟩) hB
                refine ⟨leA.trans leB, by simp [hresSz, hcolLen'], fun e hge xsC hxSz hxOK vs0 hvs0 => ?_⟩
                -- build colC via List.mapM on xsC.toList
                have hmapC : ∀ (l1 : List (Option SV)) (l2 : List (Option Val)) (r1 : List (Option SV)),
                    l1.length = l2.length → r1.length = l1.length →
                    (∀ i (h1 : i < r1.length) (h2 : i < l1.length),
                      ∀ (oc : Option Val), OptSVOK e.V l1[i] oc →
                        ∃ rC : Option Val,
                          (match oc with
                            | none => (pure none : R (Option Val))
                            | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                                else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                            | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = Except.ok rC ∧
                          OptSVOK e.V r1[i] rC) →
                    (∀ i (h1 : i < l1.length) (h2 : i < l2.length), OptSVOK e.V l1[i] l2[i]) →
                    ∃ r2 : List (Option Val),
                      (l2.mapM (m := R) fun
                        | none => pure none
                        | some (.vec es) => if es.size = es0.length then pure (some es[el]!)
                            else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                        | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = Except.ok r2 ∧
                      r2.length = r1.length ∧
                      ∀ i (h1 : i < r1.length) (h2 : i < r2.length), OptSVOK e.V r1[i] r2[i] := by
                  intro l1; induction l1 with
                  | nil =>
                    intro l2 r1 hl hr _ _
                    cases l2 with | cons _ _ => simp at hl | nil =>
                    cases r1 with | cons _ _ => simp at hr | nil =>
                    exact ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
                  | cons a l1 ih =>
                    intro l2 r1 hl hr hm ho
                    cases l2 with | nil => simp at hl | cons b l2 =>
                    cases r1 with | nil => simp at hr | cons c r1 =>
                    obtain ⟨rc, hrc, hokc⟩ := hm 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) b
                      (ho 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
                    obtain ⟨r2, hr2, hr2l, hok2⟩ := ih l2 r1 (Nat.succ.inj hl) (Nat.succ.inj hr)
                      (fun i h1 h2 => hm (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
                      (fun i h1 h2 => ho (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
                    refine ⟨rc :: r2, ?_, by simp [hr2l], fun i h1 h2 => ?_⟩
                    · rw [List.mapM_cons]
                      change (match b with
                        | none => (pure none : R (Option Val))
                        | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                            else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                        | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) >>= _ = _
                      rw [hrc]
                      dsimp only [bind, Except.bind]
                      rw [hr2]; rfl
                    cases i with
                    | zero => exact hokc
                    | succ i => exact hok2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                obtain ⟨colCL, hcolCL, hcolCLLen, hcolCLOK⟩ := hmapC xs.toList xsC.toList colL
                  (by simp [hxSz]) hcolLen
                  (fun i h1 h2 oc hoc => hcolMap i h1 h2 e oc hoc)
                  (fun i h1 h2 => by
                    have h1' : i < xs.size := by simpa using h1
                    have h2' : i < xsC.size := by simpa using h2
                    have := hxOK i h1'
                    rw [getElem!_pos xs i h1', getElem!_pos xsC i h2'] at this
                    exact this)
                have hvs0Sz : vs0.size = es0.length := by have := SVsOK.length hvs0; simp at this; omega
                have hleaf : leafTy vs0[el]! = some t := by
                  have hok_el := SVsOK.getElem hvs0 el hel_lt (by simp; omega)
                  rw [getElem!_pos es0 el hel_lt] at ht
                  rw [getElem!_pos vs0 el (by omega)]
                  simp only [Array.getElem_toList] at hok_el
                  cases hes : es0[el] with
                  | int w _ => rw [hes] at ht hok_el; simp [svLeafTy] at ht; subst ht; rw [hok_el]; rfl
                  | flt k _ => rw [hes] at ht hok_el; simp [svLeafTy] at ht; subst ht; rw [hok_el]; rfl
                  | ptr _ _ _ | vec _ | agg _ | unset => rw [hes] at ht; simp [svLeafTy] at ht
                obtain ⟨resC, hcolC, hresCSz, hresCOK⟩ := hcolOK e hge colCL.toArray
                  (by simp [hcolCLLen]) (fun i hi => by
                    have hi' : i < colL.length := by simpa using hi
                    rw [getElem!_pos colL.toArray i hi, getElem!_pos colCL.toArray i (by simp [hcolCLLen]; exact hi')]
                    exact hcolCLOK i hi' (by omega))
                refine ⟨colCL.toArray, by rw [Array.mapM_eq_mapM_toList, hcolCL]; rfl,
                  t, hleaf, resC, hcolC, by simpa [hcolLen'] using hresCSz, fun i hi => ?_⟩
                exact hresCOK i (by simp [hcolLen']; exact hi))
          simp only [List.length_range] at hcolsLen
          refine ⟨le1, by simp, fun e hge xsC hxSz hxOK => ?_⟩
          have hfa := findSome_agree hxSz.symm hxOK
          rw [hf] at hfa
          cases hfC : xsC.find? Option.isSome with
          | none => rw [hfC] at hfa; exact hfa.elim
          | some optC =>
            rw [hfC] at hfa
            cases optC with
            | none => exact hfa.elim
            | some vC =>
              cases vC with
              | vec vs0 =>
                have hvs0Sz : vs0.size = es0.length := by have := SVsOK.length hfa; simp at this; omega
                -- run the concrete `for e in [0:vs0.size]` loop
                let stepC (el : Nat) (acc : Array (Array (Val × Bool))) : R (Array (Array (Val × Bool))) := do
                  let col ← xsC.mapM fun
                    | none => pure none
                    | some (.vec es) => if es.size = vs0.size then pure (some es[el]!)
                        else throw (.unsupported "SIMD reduction of mixed vector sizes")
                    | some _ => throw (.unsupported "SIMD reduction of a vector and a scalar")
                  let some t := leafTy vs0[el]! | throw (.unsupported "SIMD reduction operand")
                  pure (acc.push (← column op s ftz scan t col))
                have hind : ∀ k0 ≤ es0.length,
                    ∃ colsC : Array (Array (Val × Bool)),
                      (List.range k0).foldlM (fun acc el => stepC el acc) #[] = .ok colsC ∧
                      colsC.size = k0 ∧
                      ∀ el < k0, colsC[el]!.size = xs.size ∧
                        ∀ i < xs.size, SVOK e.V cols[el]![i]! colsC[el]![i]!.1 ∧ colsC[el]![i]!.2 = false := by
                  intro k0; induction k0 with
                  | zero => intro _; exact ⟨#[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
                  | succ k0 ih =>
                    intro hk0
                    obtain ⟨c1, hc1, hsz1, hok1⟩ := ih (by omega)
                    have hkel := hcols k0 (by omega) (by simp; omega)
                    simp only [List.getElem_range] at hkel
                    obtain ⟨_, hcolStep⟩ := hkel
                    obtain ⟨colC, hmapC, t, hleaf, resC, hcolC, hresCSz, hresCOK⟩ :=
                      hcolStep e hge xsC hxSz hxOK vs0 hfa
                    rw [List.range_succ, List.foldlM_append, hc1]
                    simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
                    have hstepk : stepC k0 c1 = .ok (c1.push resC) := by
                      dsimp only [stepC]
                      simp only [hvs0Sz]
                      rw [hmapC]
                      simp only [bind, Except.bind, hleaf, hcolC, pure, Except.pure]
                    rw [hstepk]
                    refine ⟨c1.push resC, rfl, by simp [hsz1], fun el hel => ?_⟩
                    by_cases heq : el = k0
                    · rw [heq, getElem!_pos (c1.push resC) k0 (by simp [hsz1]),
                        getElem!_pos cols k0 (by omega)]
                      have hpe : (c1.push resC)[k0]'(by simp [hsz1]) = resC := by
                        have := @Array.getElem_push_eq _ c1 resC
                        simpa [hsz1] using this
                      rw [hpe]
                      exact ⟨hresCSz, hresCOK⟩
                    · have hel' : el < k0 := by omega
                      rw [getElem!_pos (c1.push resC) el (by simp [hsz1]; omega),
                        Array.getElem_push_lt (by omega), ← getElem!_pos c1 el (by omega)]
                      exact hok1 el hel'
                obtain ⟨colsC, hcolsC, hcolsCSz, hcolsCOK⟩ := hind es0.length (Nat.le_refl _)
                let resC := (Array.range xsC.size).map fun i =>
                  { val := Val.vec (colsC.map (·[i]!.1)), approx := colsC.any (·[i]!.2) : Out }
                refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
                · unfold reduceGroup
                  simp only [hfC, bind, Except.bind, pure, Except.pure]
                  rw [forIn_range_except_eq (f := stepC)]
                  · rw [hvs0Sz, hcolsC]
                  · intro el acc
                    dsimp only [stepC]
                    simp only [bind, Except.bind, pure, Except.pure]
                    generalize hm : xsC.mapM (m := R) (fun
                      | none => Except.ok none
                      | some (.vec es) =>
                        if es.size = vs0.size then Except.ok (some es[el]!)
                        else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                      | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = r
                    cases r with
                    | error err => rfl
                    | ok col =>
                      dsimp only
                      cases leafTy vs0[el]! with
                      | none => simp [throw, throwThe, MonadExceptOf.throw]
                      | some t =>
                        dsimp only
                        cases column op s ftz scan t col with
                        | error err => rfl
                        | ok r' => rfl
                · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
                  simp only [Array.getElem_map, Array.getElem_range, resC]
                  refine ⟨?_, trivial, ?_⟩
                  · show SVsOK e.V (cols.map (·[i]!)) (colsC.map (·[i]!.1)).toList
                    rw [Array.toList_map]
                    refine svsOK_of_getElem (by simp [hcolsLen, hcolsCSz]) fun el h1' h2' => ?_
                    have hel : el < es0.length := by simp [hcolsLen] at h1'; exact h1'
                    simp only [List.getElem_map, Array.getElem_toList]
                    have := (hcolsCOK el hel).2 i hi
                    rw [getElem!_pos cols el (by omega), getElem!_pos colsC el (by omega)] at this
                    exact this.1
                  · rw [Array.any_eq_false]
                    intro el hel
                    have hel' : el < es0.length := by omega
                    have := (hcolsCOK el hel').2 i hi
                    rw [getElem!_pos colsC el (by omega)] at this
                    simp [this.2]
              | _ => exact hfa.elim
        · simp only [hnpos, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
      | int w a =>
        dsimp only [svLeafTy] at h
        obtain ⟨hle, hrsSz, hcol⟩ := symColumn_ok hpow h
        refine ⟨hle, hrsSz, fun e hge xsC hxSz hxOK => ?_⟩
        have hfa := findSome_agree hxSz.symm hxOK
        rw [hf] at hfa
        cases hfC : xsC.find? Option.isSome with
        | none => rw [hfC] at hfa; exact hfa.elim
        | some optC =>
          rw [hfC] at hfa
          cases optC with
          | none => exact hfa.elim
          | some vC =>
            have hv' : vC = .int w (Int.u64 (Arg.val e.V w a)) := hfa
            obtain ⟨resC, hcolC, hresCSz, hresCOK⟩ := hcol e hge xsC hxSz hxOK
            refine ⟨resC.map fun (v, ap) => { val := v, approx := ap }, ?_, by simp [hresCSz], fun i hi => ?_⟩
            · unfold reduceGroup
              simp only [hfC, hv', leafTy, hcolC, bind, Except.bind, pure, Except.pure]
            · rw [getElem!_pos (resC.map _) i (by simp [hresCSz]; exact hi)]
              simp only [Array.getElem_map]
              have := hresCOK i hi
              rw [getElem!_pos resC i (by omega)] at this
              exact ⟨this.1, trivial, this.2⟩
      | flt k a =>
        dsimp only [svLeafTy] at h
        obtain ⟨hle, hrsSz, hcol⟩ := symColumn_ok hpow h
        refine ⟨hle, hrsSz, fun e hge xsC hxSz hxOK => ?_⟩
        have hfa := findSome_agree hxSz.symm hxOK
        rw [hf] at hfa
        cases hfC : xsC.find? Option.isSome with
        | none => rw [hfC] at hfa; exact hfa.elim
        | some optC =>
          rw [hfC] at hfa
          cases optC with
          | none => exact hfa.elim
          | some vC =>
            have hv' : vC = .flt k (Int.u64 (Arg.val e.V k.bits a)) := hfa
            obtain ⟨resC, hcolC, hresCSz, hresCOK⟩ := hcol e hge xsC hxSz hxOK
            refine ⟨resC.map fun (v, ap) => { val := v, approx := ap }, ?_, by simp [hresCSz], fun i hi => ?_⟩
            · unfold reduceGroup
              simp only [hfC, hv', leafTy, hcolC, bind, Except.bind, pure, Except.pure]
            · rw [getElem!_pos (resC.map _) i (by simp [hresCSz]; exact hi)]
              simp only [Array.getElem_map]
              have := hresCOK i hi
              rw [getElem!_pos resC i (by omega)] at this
              exact ⟨this.1, trivial, this.2⟩
      | ptr _ _ _ | agg _ | unset =>
        simp [svLeafTy] at h; exact (sm_unsup_ok h).elim

/-! ## `selectActiveLane`, `symCollSubgroup`, and `symCombine` -/

private theorem actOK_on {V : Nat → PBV} {act : Array (Option (Array SV))}
    {actC : Array (Option (Array Val))} (ha : ActOK V act actC) (l : Nat) :
    (act[l]?.getD none).isSome = (match actC[l]? with | some (some _) => true | _ => false) := by
  obtain ⟨hsz1, hsz2, hlanes⟩ := ha
  by_cases hl : l < SIMD
  · have h := hlanes l hl
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
    rw [getElem!_pos act l (by omega), getElem!_pos actC l (by omega)] at h
    cases h1 : act[l]'(by omega) with
    | none =>
      cases h2 : actC[l]'(by omega) with
      | none => rfl
      | some _ => rw [h1, h2] at h; exact h.elim
    | some _ =>
      cases h2 : actC[l]'(by omega) with
      | none => rw [h1, h2] at h; exact h.elim
      | some _ => rfl
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]; rfl

mutual
private theorem iteSV_ok_side {e : SEnv} {c : Arg} (side : Bool) :
    ∀ {x y r : SV} {s0 s1 : SS},
      (iteSV c x y).run s0 = .ok (r, s1) →
      SLe s0 s1 ∧ (Good e s1 → ((c.val e.V 1).getLsbD 0 = side) →
        ∀ v, SVOK e.V (if side then x else y) v → SVOK e.V r v)
  | .int w a, .int w' b, r, s0, s1, h => by
    unfold iteSV at h; dsimp only at h
    cases hw : (w == w') with
    | false =>
      simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
    | true =>
      simp only [hw, ↓reduceIte, bind, pure_bind] at h
      have hweq : w = w' := beq_iff_eq.mp hw; subst hweq
      obtain ⟨res, s', h1, h2⟩ := sm_bind_ok h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      obtain ⟨hf, hob⟩ := sm_liftD_ok h1
      obtain ⟨hs, hv⟩ := ite_val hf
      refine ⟨⟨hs, fun q hq => hob ▸ hq⟩, fun hg hside v hv0 => ?_⟩
      have hv' := hv e.V e.m0 e.mf hg.1
      rw [hside] at hv'
      cases side <;> simpa [SVOK, hv'] using hv0
  | .flt k a, .flt k' b, r, s0, s1, h => by
    unfold iteSV at h; dsimp only at h
    cases hk : (k == k') with
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
    | true =>
      simp only [hk, ↓reduceIte, bind, pure_bind] at h
      cases fkind_beq hk
      obtain ⟨res, s', h1, h2⟩ := sm_bind_ok h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      obtain ⟨hf, hob⟩ := sm_liftD_ok h1
      obtain ⟨hs, hv⟩ := ite_val hf
      refine ⟨⟨hs, fun q hq => hob ▸ hq⟩, fun hg hside v hv0 => ?_⟩
      have hv' := hv e.V e.m0 e.mf hg.1
      rw [hside] at hv'
      cases side <;> simpa [SVOK, hv'] using hv0
  | .ptr as al a, .ptr as' al' b, r, s0, s1, h => by
    unfold iteSV at h
    by_cases hsame : (as == as' && al == al') = true
    · simp only [hsame, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      obtain ⟨res, s', h1, h2⟩ := sm_bind_ok h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      obtain ⟨hf, hob⟩ := sm_liftD_ok h1
      obtain ⟨hs, hv⟩ := ite_val hf
      refine ⟨⟨hs, fun q hq => hob ▸ hq⟩, fun hg hside v hv0 => ?_⟩
      have hv' := hv e.V e.m0 e.mf hg.1
      rw [hside] at hv'
      cases side <;> simpa [SVOK, hv'] using hv0
    · have hsf : (as == as' && al == al') = false := by cases hx : (as == as' && al == al') <;> simp_all
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at h
      cases c with
      | node _ => exact (sm_unsup_ok h).elim
      | imm n =>
        obtain ⟨rfl, rfl⟩ := sm_pure_ok h
        refine ⟨SLe.refl _, fun _ hside v hv0 => ?_⟩
        have hbit : decide (n % 2 = 1) = side := by
          rw [← hside]
          simp only [Arg.val, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero,
            Nat.pow_one, Nat.mod_mod]
        cases side
        · have hne : ¬ n % 2 = 1 := by intro he; simp [he] at hbit
          simpa [hne] using hv0
        · have he : n % 2 = 1 := by
            by_cases h' : n % 2 = 1; exact h'; simp [h'] at hbit
          simpa [he] using hv0
  | .vec xs, .vec ys, r, s0, s1, h => by
    unfold iteSV at h; dsimp only at h
    cases hl : (xs.length == ys.length) with
    | false =>
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
    | true =>
      simp only [hl, ↓reduceIte, bind, pure_bind] at h
      obtain ⟨zs, s', h1, h2⟩ := sm_bind_ok h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      obtain ⟨hle, hok⟩ := iteSVList_ok_side side h1
      refine ⟨hle, fun hg hside v hv0 => ?_⟩
      cases side <;> (cases v with | vec vs => exact hok hg hside vs.toList hv0 | _ => exact hv0.elim)
  | .agg xs, .agg ys, r, s0, s1, h => by
    unfold iteSV at h; dsimp only at h
    cases hl : (xs.length == ys.length) with
    | false =>
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
    | true =>
      simp only [hl, ↓reduceIte, bind, pure_bind] at h
      obtain ⟨zs, s', h1, h2⟩ := sm_bind_ok h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      obtain ⟨hle, hok⟩ := iteSVList_ok_side side h1
      refine ⟨hle, fun hg hside v hv0 => ?_⟩
      cases side <;> (cases v with | agg vs => exact hok hg hside vs.toList hv0 | _ => exact hv0.elim)
  | .int _ _, .flt _ _, _, _, _, h | .int _ _, .ptr _ _ _, _, _, _, h | .int _ _, .vec _, _, _, _, h | .int _ _, .agg _, _, _, _, h | .int _ _, .unset, _, _, _, h
  | .flt _ _, .int _ _, _, _, _, h | .flt _ _, .ptr _ _ _, _, _, _, h | .flt _ _, .vec _, _, _, _, h | .flt _ _, .agg _, _, _, _, h | .flt _ _, .unset, _, _, _, h
  | .ptr _ _ _, .int _ _, _, _, _, h | .ptr _ _ _, .flt _ _, _, _, _, h | .ptr _ _ _, .vec _, _, _, _, h | .ptr _ _ _, .agg _, _, _, _, h | .ptr _ _ _, .unset, _, _, _, h
  | .vec _, .int _ _, _, _, _, h | .vec _, .flt _ _, _, _, _, h | .vec _, .ptr _ _ _, _, _, _, h | .vec _, .agg _, _, _, _, h | .vec _, .unset, _, _, _, h
  | .agg _, .int _ _, _, _, _, h | .agg _, .flt _ _, _, _, _, h | .agg _, .ptr _ _ _, _, _, _, h | .agg _, .vec _, _, _, _, h | .agg _, .unset, _, _, _, h
  | .unset, _, _, _, _, h => (sm_unsup_ok h).elim

private theorem iteSVList_ok_side {e : SEnv} {c : Arg} (side : Bool) :
    ∀ {xs ys zs : List SV} {s0 s1 : SS},
      (iteSV.iteSVList c xs ys).run s0 = .ok (zs, s1) →
      SLe s0 s1 ∧ (Good e s1 → ((c.val e.V 1).getLsbD 0 = side) →
        ∀ vs, SVsOK e.V (if side then xs else ys) vs → SVsOK e.V zs vs)
  | [], [], zs, s0, s1, h => by
    unfold iteSV.iteSVList at h
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, fun _ _ vs hvs => by cases side <;> exact hvs⟩
  | x :: xs, y :: ys, zs, s0, s1, h => by
    unfold iteSV.iteSVList at h
    obtain ⟨z, sA, h1, h2⟩ := sm_bind_ok h
    obtain ⟨zt, sB, h3, h4⟩ := sm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
    obtain ⟨le1, hok1⟩ := iteSV_ok_side side h1
    obtain ⟨le2, hok2⟩ := iteSVList_ok_side side h3
    refine ⟨le1.trans le2, fun hg hside vs hvs => ?_⟩
    cases vs with
    | nil => cases side <;> exact hvs.elim
    | cons v vs =>
      cases side
      · exact ⟨hok1 (hg.mono le2) hside v hvs.1, hok2 hg hside vs hvs.2⟩
      · exact ⟨hok1 (hg.mono le2) hside v hvs.1, hok2 hg hside vs hvs.2⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => (sm_unsup_ok h).elim
end

private theorem iteSV_ok_left {e : SEnv} {c : Arg} {x y r : SV} {s0 s1 : SS}
    (h : (iteSV c x y).run s0 = .ok (r, s1)) (hg : Good e s1) (hc : holds e.V c)
    {v : Val} (hv : SVOK e.V x v) : SVOK e.V r v :=
  (iteSV_ok_side (e := e) true h).2 hg hc v hv

private theorem iteSV_ok_right {e : SEnv} {c : Arg} {x y r : SV} {s0 s1 : SS}
    (h : (iteSV c x y).run s0 = .ok (r, s1)) (hg : Good e s1) (hc : ¬ holds e.V c)
    {v : Val} (hv : SVOK e.V y v) : SVOK e.V r v :=
  (iteSV_ok_side (e := e) false h).2 hg (by
    cases hx : (c.val e.V 1).getLsbD 0 with
    | false => rfl
    | true => exact absurd hx hc) v hv

private theorem selectActiveLane_ok {e : SEnv} {g W : Nat} (hW : W ≤ 32) {target : Arg}
    {alanes : List Nat} (hmem : ∀ l ∈ alanes, g ≤ l ∧ l < g + W)
    {valOf : Nat → SM SV} {valC : Nat → Val}
    (hval : ∀ l ∈ alanes, ∀ s sv s', (valOf l).run s = .ok (sv, s') →
      SLe s s' ∧ (Good e s' → SVOK e.V sv (valC l)))
    {ss ss' : SS} {acc : SV} {hit : Arg}
    (h : (selectActiveLane g target alanes valOf).run ss = .ok ((acc, hit), ss')) :
    SLe ss ss' ∧ (Good e ss' →
      (holds e.V hit ↔ ∃ l ∈ alanes, (target.val e.V 64).toNat = l - g) ∧
      (∀ l ∈ alanes, (target.val e.V 64).toNat = l - g → SVOK e.V acc (valC l))) := by
  unfold selectActiveLane at h
  cases alanes with
  | nil => exact (sm_unsup_ok h).elim
  | cons l0 rest =>
    obtain ⟨hit0, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨acc0, s2, h3, h4⟩ := sm_bind_ok h2
    obtain ⟨hf1, hob1⟩ := sm_liftD_ok h1
    obtain ⟨hs1, hv1⟩ := eq_val hf1
    have le1 : SLe ss s1 := ⟨hs1, fun x hx => hob1 ▸ hx⟩
    obtain ⟨le2, hacc0⟩ := hval l0 (.head _) s1 acc0 s2 h3
    have hfold := sm_foldlM_ok rest
      (fun done p s => Good e s →
        (holds e.V p.2 ↔ ∃ l ∈ l0 :: done, (target.val e.V 64).toNat = l - g) ∧
        (∀ l ∈ l0 :: done, (target.val e.V 64).toNat = l - g → SVOK e.V p.1 (valC l)))
      (fun done l rtail p s p1 s' hdone hinv hst => by
        have hl_in : l ∈ l0 :: rest := .tail _ (by rw [← hdone]; exact List.mem_append_right _ (.head _))
        have hl_bd : l - g < 2 ^ 64 := by
          have := hmem l hl_in; omega
        obtain ⟨eqA, sA, hA, hB⟩ := sm_bind_ok hst
        obtain ⟨hit', sB, hC, hD⟩ := sm_bind_ok hB
        obtain ⟨vl, sC, hE, hF⟩ := sm_bind_ok hD
        obtain ⟨acc', sD, hG, hH⟩ := sm_bind_ok hF
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hH
        obtain ⟨hfA, hobA⟩ := sm_liftD_ok hA
        obtain ⟨hsA, hvA⟩ := eq_val hfA
        have leA : SLe s sA := ⟨hsA, fun x hx => hobA ▸ hx⟩
        obtain ⟨leB, hvOr⟩ := sm_or1_ok hC
        obtain ⟨leC, hvl⟩ := hval l hl_in sB vl sC hE
        have leD : SLe sC s' := (iteSV_ok_side (e := e) true hG).1
        refine ⟨leA.trans (leB.trans (leC.trans leD)), fun hge => ?_⟩
        have hgeC := hge.mono leD
        have hgeB := hgeC.mono leC
        have hgeA := hgeB.mono leB
        have hge0 := hgeA.mono leA
        obtain ⟨hhit0, hacc0'⟩ := hinv hge0
        have heq_iff : holds e.V eqA ↔ (target.val e.V 64).toNat = l - g := by
          rw [hvA e.V e.m0 e.mf hgeA.1]
          have himm : ((Arg.imm (l - g)).val e.V 64).toNat = l - g := by
            simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hl_bd
          constructor
          · intro hbv; rw [hbv, himm]
          · intro hnat; apply BitVec.eq_of_toNat_eq; rw [himm]; exact hnat
        refine ⟨?_, ?_⟩
        · rw [hvOr e hgeB, hhit0, heq_iff]
          constructor
          · rintro (⟨lx, hlx, htx⟩ | htl)
            · exact ⟨lx, by
                simp only [List.mem_cons] at hlx ⊢
                rcases hlx with h0 | hlx
                · exact .inl h0
                · exact .inr (List.mem_append_left _ hlx), htx⟩
            · exact ⟨l, .tail _ (List.mem_append_right _ (.head _)), htl⟩
          · rintro ⟨lx, hlx, htx⟩
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hlx
            rcases hlx with h0 | h1' | h2'
            · exact .inl ⟨l0, .head _, h0 ▸ htx⟩
            · exact .inl ⟨lx, .tail _ h1', htx⟩
            · exact .inr (h2' ▸ htx)
        · intro lx hlx htx
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hlx
          by_cases hlt : (target.val e.V 64).toNat = l - g
          · have hlx_eq : lx = l := by
              have hb1 := hmem lx (by
                rcases hlx with h0 | h1' | h2'
                · rw [h0]; exact .head _
                · exact .tail _ (by rw [← hdone]; exact List.mem_append_left _ h1')
                · rw [h2']; exact hl_in)
              have hb2 := hmem l hl_in
              have hsub : lx - g = l - g := htx.symm.trans hlt
              have := hb1.1; have := hb2.1
              clear hhit0 hacc0' hinv hdone hmem
              omega
            subst hlx_eq
            have htrue : holds e.V eqA := heq_iff.mpr hlt
            exact iteSV_ok_left hG hge htrue (hvl hgeC)
          · have hlx_old : lx ∈ l0 :: done := by
              rcases hlx with h0 | h1' | h2'
              · rw [h0]; exact .head _
              · exact .tail _ h1'
              · exact absurd (h2' ▸ htx) hlt
            have hfalse : ¬ holds e.V eqA := fun h => hlt (heq_iff.mp h)
            exact iteSV_ok_right hG hge hfalse (hacc0' lx hlx_old htx))
      rest [] (acc0, hit0) s2 (acc, hit) ss' rfl
      (fun hge => by
        have hge1 := hge.mono le2
        have hl0_bd : l0 - g < 2 ^ 64 := by have := hmem l0 (.head _); omega
        have heq0 : holds e.V hit0 ↔ (target.val e.V 64).toNat = l0 - g := by
          rw [hv1 e.V e.m0 e.mf hge1.1]
          have himm : ((Arg.imm (l0 - g)).val e.V 64).toNat = l0 - g := by
            simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hl0_bd
          constructor
          · intro hbv; rw [hbv, himm]
          · intro hnat; apply BitVec.eq_of_toNat_eq; rw [himm]; exact hnat
        refine ⟨by simpa using heq0, fun lx hlx _ => ?_⟩
        simp only [List.mem_singleton] at hlx; subst hlx
        exact hacc0 hge)
      h4
    exact ⟨le1.trans (le2.trans hfold.1), hfold.2⟩

private theorem bind_ite_eq {α β : Type} (p : Prop) [Decidable p] (t e : R α) (f : α → R β) :
    ((if p then t else e) >>= f) = if p then (t >>= f) else (e >>= f) := by
  split <;> rfl

private theorem match_src_yield_eq {g W l : Nat} {o : Array Out} {own : Val} {cf : Bool}
    (onF : Nat → Bool) (argAt : Nat → Nat → R Val) (argOwn : R Val) (src : Option (Int × Bool)) :
    (match src with
      | none => pure (ForInStep.yield (o.set! l { val := own }))
      | some (si, fill) =>
        if (0 : Int) ≤ si ∧ si < (W : Int) ∧ onF (g + si.toNat) = true then
          argAt (g + si.toNat) (if fill = true then 1 else 0) >>= fun v =>
            pure (ForInStep.yield (o.set! l { val := v }))
        else
          (if (fill && cf) = true then argOwn else pure own) >>= fun v =>
            pure (ForInStep.yield (o.set! l { val := v, inactive := true }))) =
    ((match src with
      | none => pure ({ val := own } : Out)
      | some (si, fill) =>
        if (0 : Int) ≤ si ∧ si < (W : Int) ∧ onF (g + si.toNat) = true then
          argAt (g + si.toNat) (if fill = true then 1 else 0) >>= fun v =>
            pure ({ val := v } : Out)
        else
          (if (fill && cf) = true then argOwn else pure own) >>= fun v =>
            pure ({ val := v, inactive := true } : Out)) >>= fun x => pure (ForInStep.yield (o.set! l x))) := by
  cases src with
  | none => rfl
  | some p => cases p; simp only [bind_assoc, pure_bind, bind_ite_eq]

private theorem collAll_eq_foldlM (c : Coll) (hmma : ∀ rk, c.kind ≠ .mma rk)
    (act : Array (Option (Array Val))) :
    let W := if c.quad then 4 else SIMD
    collAll c act =
      (List.range (SIMD / W)).foldlM (fun outs gi => collSubgroupC c act (gi * W) W outs)
        (Array.replicate SIMD default) := by
  intro W
  unfold collAll
  split
  · rename_i rk hck; exact absurd hck (hmma rk)
  dsimp only
  rw [bind_pure, forIn_range_except_eq (f := fun gi outs => collSubgroupC c act (gi * W) W outs)]
  intro gi outs
  unfold collSubgroupC; dsimp only [W]
  have hfilter_eq : ∀ (f : Nat → Bool) (xs : List Nat),
      (∀ l, f l = cOn act l) → xs.filter f = xs.filter (cOn act) :=
    fun _ _ h => List.filter_congr (fun l _ => h l)
  rw [hfilter_eq _ _ (fun l => by unfold cOn; cases act[l]? with | none => rfl | some o => cases o <;> rfl)]
  cases (List.range' (gi * (if c.quad = true then 4 else SIMD)) (if c.quad = true then 4 else SIMD)).filter (cOn act) with
  | nil => rfl
  | cons l0 ls =>
    have hfor_set : ∀ (lanes : List Nat) (f : Nat → Out) (o : Array Out),
        (forIn (m := R) lanes o fun l acc => pure (.yield (acc.set! l (f l)))) =
          pure (lanes.foldl (fun acc l => acc.set! l (f l)) o) := by
      intro lanes f; induction lanes with
      | nil => intro o; rfl
      | cons l ls ih => intro o; simp only [List.forIn_cons, List.foldl_cons, pure, Except.pure, bind, Except.bind]; exact ih _
    dsimp only
    cases hck : c.kind with
    | mma rk => exact absurd hck (hmma rk)
    | sync => rfl
    | reduce _ _ | scan _ _ _ =>
      unfold cOn cArg; simp only [bind_assoc, pure_bind]
      refine congrArg (Bind.bind _) (funext fun xs => congrArg (Bind.bind _) (funext fun rs => ?_))
      rw [hfor_set, pure_bind]
    | any | all =>
      unfold cArg; simp only [bind_assoc, pure_bind]
      congr 1
      · rw [← forIn_list_except]
        refine congrArg (forIn (m := R) (l0 :: ls) _) (funext fun l => funext fun r => ?_)
        simp only [bind_assoc, pure_bind]; rfl
      · funext r; rw [hfor_set, pure_bind]
    | ballot w | activeMask w =>
      unfold cArg; simp only [bind_assoc, pure_bind]
      congr 1
      · rw [← forIn_list_except]
        refine congrArg (forIn (m := R) (l0 :: ls) _) (funext fun l => funext fun b => ?_)
        simp only [bind_assoc, pure_bind, bind_ite_eq]; rfl
      · funext bits; rw [hfor_set, pure_bind]
    | isFirst => simp only [pure_bind, hfor_set]
    | broadcastFirst =>
      unfold cArg; simp only [bind_assoc, pure_bind]
      refine congrArg (Bind.bind (m := R) _) (funext fun v => ?_)
      rw [hfor_set, pure_bind]
    | shuffle | broadcast | shuffleXor | rotateDown | rotateUp =>
      dsimp only; rw [← forIn_list_except]; congr 1
      refine congrArg (forIn (m := R) (l0 :: ls) outs) (funext fun l => funext fun o => ?_)
      unfold collShuffleLaneC cArg cOn
      simp only [hck, bind_assoc, pure_bind, bind_ite_eq]; rfl
    | shuffleDown | shuffleUp =>
      dsimp only; rw [← forIn_list_except]; congr 1
      refine congrArg (forIn (m := R) (l0 :: ls) outs) (funext fun l => funext fun o => ?_)
      unfold collShuffleLaneC
      simp only [hck, bind_assoc, pure_bind]
      refine congrArg (Bind.bind (m := R) _) (funext fun own =>
        congrArg (Bind.bind (m := R) _) (funext fun dv =>
          congrArg (Bind.bind (m := R) _) (funext fun d => ?_)))
      exact match_src_yield_eq (cf := false) (cOn act) (cArg act) (cArg act l 1) _
    | fillUp cf | fillDown cf =>
      dsimp only; rw [← forIn_list_except]; congr 1
      refine congrArg (forIn (m := R) (l0 :: ls) outs) (funext fun l => funext fun o => ?_)
      unfold collShuffleLaneC cFillMod cArg cOn
      simp only [hck, bind_assoc, pure_bind, ↓reduceIte]
      refine congrArg (Bind.bind (m := R) _) (funext fun own =>
        congrArg (Bind.bind (m := R) _) (funext fun dv =>
          congrArg (Bind.bind (m := R) _) (funext fun d => ?_)))
      cases act[l]? with
      | none =>
        simp only [pure_bind]
        exact match_src_yield_eq (cf := cf) (cOn act) (cArg act) _ _
      | some opt =>
        cases opt with
        | none =>
          simp only [pure_bind]
          exact match_src_yield_eq (cf := cf) (cOn act) (cArg act) _ _
        | some a =>
          by_cases hgt : a.size > 3
          · simp only [hgt, ↓reduceIte, bind_assoc, pure_bind]
            refine congrArg (Bind.bind (m := R) _) (funext fun mv =>
              congrArg (Bind.bind (m := R) _) (funext fun m =>
                match_src_yield_eq (cf := cf) (cOn act) (cArg act) _ _))
          · simp only [hgt, ↓reduceIte, pure_bind]
            exact match_src_yield_eq (cf := cf) (cOn act) (cArg act) _ _

private theorem foldl_set!_size {α : Type} [Inhabited α] (lanes : List Nat) (f : Nat → α) (o : Array α) :
    (lanes.foldl (fun a l => a.set! l (f l)) o).size = o.size := by
  induction lanes generalizing o with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons, ih, Array.set!, Array.size_setIfInBounds]

private theorem foldl_set!_get! {α : Type} [Inhabited α] (lanes : List Nat) (f : Nat → α)
    (o : Array α) (hl : ∀ l ∈ lanes, l < o.size) (j : Nat) (hj : j < o.size) :
    (lanes.foldl (fun a l => a.set! l (f l)) o)[j]! = if j ∈ lanes then f j else o[j]! := by
  induction lanes generalizing o with
  | nil => simp
  | cons l ls ih =>
    have hsz : (o.set! l (f l)).size = o.size := by rw [Array.set!, Array.size_setIfInBounds]
    simp only [List.foldl_cons]
    rw [ih (o.set! l (f l)) (fun x hx => by rw [hsz]; exact hl x (.tail _ hx)) (by rw [hsz]; exact hj)]
    by_cases hmem : j ∈ ls
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false]
      rw [getElem!_pos (o.set! l (f l)) j (by omega)]
      by_cases hjl : j = l
      · subst hjl; simp only [↓reduceIte, Array.set!, Array.getElem_setIfInBounds_self]
      · have hne : l ≠ j := fun h => hjl h.symm
        simp only [hjl, ↓reduceIte]
        rw [show (o.set! l (f l))[j]'(by omega) = o[j]'hj by
          simp only [Array.set!, Array.getElem_setIfInBounds_ne hj hne]]
        rw [getElem!_pos o j hj]

private theorem mem_range'_iff {g W l : Nat} : l ∈ List.range' g W ↔ g ≤ l ∧ l < g + W := by
  rw [List.mem_range'_1]

private theorem sm_arg_ok {act : Array (Option (Array SV))} {actC : Array (Option (Array Val))}
    {V : Nat → PBV} (ha : ActOK V act actC) {l k : Nat} {sv : SV} {s s' : SS}
    (h : (match act[l]? with
      | some (some a) => match a[k]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (sv, s')) :
    s' = s ∧ l < SIMD ∧ (act[l]!).isSome = true ∧
    ∃ vc : Val, cArg actC l k = .ok vc ∧ SVOK V sv vc := by
  obtain ⟨hsz1, hsz2, hlanes⟩ := ha
  unfold cArg
  by_cases hl : l < SIMD
  · have hok := hlanes l hl
    rw [Array.getElem?_eq_getElem (by omega)] at h ⊢
    rw [getElem!_pos act l (by omega)] at hok ⊢
    rw [getElem!_pos actC l (by omega)] at hok
    cases h1 : act[l]'(by omega) with
    | none => rw [h1] at h; exact (sm_unsup_ok h).elim
    | some as =>
      rw [h1] at h hok
      cases h2 : actC[l]'(by omega) with
      | none => rw [h2] at hok; exact hok.elim
      | some ac =>
        rw [h2] at hok
        have hlen : as.size = ac.size := by have := SVsOK.length hok; simpa using this
        dsimp only at h ⊢
        by_cases hk : k < as.size
        · rw [Array.getElem?_eq_getElem hk] at h
          rw [Array.getElem?_eq_getElem (by omega)]
          obtain ⟨rfl, rfl⟩ := sm_pure_ok h
          refine ⟨rfl, hl, rfl, ac[k]'(by omega), rfl, ?_⟩
          have := SVsOK.getElem hok k (by simpa using hk) (by simp; omega)
          simpa [Array.getElem_toList] using this
        · rw [Array.getElem?_eq_none (by omega)] at h; exact (sm_unsup_ok h).elim
  · rw [Array.getElem?_eq_none (by omega)] at h; exact (sm_unsup_ok h).elim

private theorem zext_toNat_u64 {iw : Nat} (hiw0 : 0 < iw) (hiw64 : iw ≤ 64) {ia idx64 : Arg}
    {s s' : SS}
    (h : (zextTo64 iw ia).run s = .ok (idx64, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (idx64.val e.V 64).toNat = (ia.val e.V iw).toNat := by
  unfold zextTo64 at h
  by_cases hlt : iw < 64
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := zext_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    rw [hv e.V e.m0 e.mf hg.1, BitVec.toNat_setWidth_of_le hiw64]
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    have hiw : iw = 64 := by omega
    subst hiw
    exact ⟨SLe.refl _, fun _ _ => rfl⟩

private theorem selectActiveLane_pres {g : Nat} {target : Arg} {alanes : List Nat}
    {valOf : Nat → SM SV} (hval : ∀ l ∈ alanes, ∀ s sv s', (valOf l).run s = .ok (sv, s') → SLe s s')
    {ss ss' : SS} {acc : SV} {hit : Arg}
    (h : (selectActiveLane g target alanes valOf).run ss = .ok ((acc, hit), ss')) :
    SLe ss ss' := by
  unfold selectActiveLane at h
  cases alanes with
  | nil => exact (sm_unsup_ok h).elim
  | cons l0 rest =>
    obtain ⟨hit0, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨acc0, s2, h3, h4⟩ := sm_bind_ok h2
    obtain ⟨hf1, hob1⟩ := sm_liftD_ok h1
    have le1 : SLe ss s1 := ⟨(eq_val hf1).1, fun x hx => hob1 ▸ hx⟩
    have le2 : SLe s1 s2 := hval l0 (.head _) s1 acc0 s2 h3
    have hfold := sm_foldlM_ok rest (fun _ _ _ => True)
      (fun done l rtail p s p1 s' hdone _ hst => by
        have hl_in : l ∈ l0 :: rest := .tail _ (by rw [← hdone]; exact List.mem_append_right _ (.head _))
        obtain ⟨eqA, sA, hA, hB⟩ := sm_bind_ok hst
        obtain ⟨hit', sB, hC, hD⟩ := sm_bind_ok hB
        obtain ⟨vl, sC, hE, hF⟩ := sm_bind_ok hD
        obtain ⟨acc', sD, hG, hH⟩ := sm_bind_ok hF
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hH
        obtain ⟨hfA, hobA⟩ := sm_liftD_ok hA
        have leA : SLe s sA := ⟨(eq_val hfA).1, fun x hx => hobA ▸ hx⟩
        obtain ⟨leB, _⟩ := sm_or1_ok hC
        have leC : SLe sB sC := hval l hl_in sB vl sC hE
        have leD : SLe sC s' := (iteSV_ok_side (e := ⟨fun _ => { w := 1, bv := 0#1 }, fun _ => 0, fun _ => 0⟩) true hG).1
        exact ⟨leA.trans (leB.trans (leC.trans leD)), trivial⟩)
      rest [] (acc0, hit0) s2 (acc, hit) ss' rfl trivial h4
    exact le1.trans (le2.trans hfold.1)

private theorem arg_pure_state {act : Array (Option (Array SV))} {l k : Nat} {sv : SV} {s s' : SS}
    (h : (match act[l]? with
      | some (some a) => match a[k]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (sv, s')) :
    s' = s := by
  cases h1 : act[l]? with
  | none => rw [h1] at h; exact (sm_unsup_ok h).elim
  | some o => cases o with
    | none => rw [h1] at h; exact (sm_unsup_ok h).elim
    | some a =>
      rw [h1] at h; dsimp only at h
      cases h2 : a[k]? with
      | none => rw [h2] at h; exact (sm_unsup_ok h).elim
      | some v => rw [h2] at h; exact (sm_pure_ok h).2

private theorem selectActiveLane_arg0_ok {act : Array (Option (Array SV))} (hactSz : act.size = SIMD)
    {g W : Nat} (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {alanes : List Nat}
    (hal : ∀ sl, sl ∈ alanes ↔ g ≤ sl ∧ sl < g + W ∧ (act[sl]!).isSome = true)
    {target : Arg} {s0 s1 : SS} {v : SV} {hit : Arg}
    (h : (selectActiveLane g target alanes fun sl =>
      match act[sl]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane").run s0 = .ok ((v, hit), s1)) :
    SLe s0 s1 ∧ ∀ e, Good e s1 → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      (holds e.V hit ↔ ∃ sl ∈ alanes, (target.val e.V 64).toNat = sl - g) ∧
      ∀ sl ∈ alanes, (target.val e.V 64).toNat = sl - g →
        ∃ vc : Val, cArg actC sl 0 = .ok vc ∧ SVOK e.V v vc := by
  have hle : SLe s0 s1 := selectActiveLane_pres
    (fun _ _ sA _ sB hm => by rw [arg_pure_state hm]; exact SLe.refl _) h
  refine ⟨hle, fun e hge actC ha => ?_⟩
  let valC (sl : Nat) : Val :=
    match actC[sl]? with
    | some (some a) => match a[0]? with | some vc => vc | none => default
    | _ => default
  have hsal := (selectActiveLane_ok (e := e) (g := g) (W := W) (hW := hW32)
    (hmem := fun sl hsl => by have := (hal sl).mp hsl; exact ⟨this.1, this.2.1⟩)
    (valC := valC)
    (hval := fun sl _ sA sv sB hm => by
      obtain ⟨rfl, hsl_lt, _, vc, hvc, hokv⟩ := sm_arg_ok ha hm
      have hvc_eq : valC sl = vc := by
        simp only [valC]; unfold cArg at hvc
        cases h1' : actC[sl]? with
        | none => rw [h1'] at hvc; cases hvc
        | some o => cases o with
          | none => rw [h1'] at hvc; cases hvc
          | some a =>
            rw [h1'] at hvc; dsimp only at hvc
            cases h2' : a[0]? with
            | none => rw [h2'] at hvc; cases hvc
            | some vc' =>
              rw [h2'] at hvc; simp only [pure, Except.pure] at hvc
              simp only [h1', h2']; exact Except.ok.inj hvc
      exact ⟨SLe.refl _, fun _ => hvc_eq ▸ hokv⟩)
    h).2 hge
  -- Also prove every `sl ∈ alanes` has `a[0]? = some (valC sl)` because `selectActiveLane` called `arg sl 0` on every `sl ∈ alanes`!
  have hall_arg0 : ∀ sl ∈ alanes, ∃ sv0,
      (match act[sl]? with
        | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
        | _ => unsup "operand of an inactive lane" : SM SV).run s0 = .ok (sv0, s0) := by
    unfold selectActiveLane at h
    cases alanes with
    | nil => exact (sm_unsup_ok h).elim
    | cons l0 rest =>
      obtain ⟨hit0, sA, hA, hB⟩ := sm_bind_ok h
      obtain ⟨acc0, sB, hC, hD⟩ := sm_bind_ok hB
      have harg_inv : ∀ (l : Nat) (sX sY : SS) (sv : SV),
          (match act[l]? with
            | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
            | _ => unsup "operand of an inactive lane" : SM SV).run sX = .ok (sv, sY) →
          (match act[l]? with
            | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
            | _ => unsup "operand of an inactive lane" : SM SV).run s0 = .ok (sv, s0) := by
        intro l sX sY sv hm
        cases h1' : act[l]? with
        | none => rw [h1'] at hm; exact (sm_unsup_ok hm).elim
        | some o => cases o with
          | none => rw [h1'] at hm; exact (sm_unsup_ok hm).elim
          | some a =>
            rw [h1'] at hm; dsimp only at hm
            cases h2' : a[0]? with
            | none => rw [h2'] at hm; exact (sm_unsup_ok hm).elim
            | some v0 =>
              rw [h2'] at hm; dsimp only at hm
              obtain ⟨rfl, _⟩ := sm_pure_ok hm
              simp only [h1', h2']; rfl
      have hrest_arg : ∀ (ls : List Nat) (p : SV × Arg) (sX : SS) (r : SV × Arg) (sY : SS),
          (ls.foldlM (fun (acc, hit) l => do
            let eq ← eqN 64 target (.imm (l - g))
            let hit' ← liftD (·.or1 hit eq)
            let acc' ← iteSV eq (← (match act[l]? with
              | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
              | _ => unsup "operand of an inactive lane" : SM SV)) acc
            pure (acc', hit')) p).run sX = .ok (r, sY) →
          ∀ sl ∈ ls, ∃ sv0,
            (match act[sl]? with
              | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
              | _ => unsup "operand of an inactive lane" : SM SV).run s0 = .ok (sv0, s0) := by
        intro ls; induction ls with
        | nil => intro _ _ _ _ _ _ hsl; cases hsl
        | cons lx ls ih =>
          intro p sX r sY hm sl hsl
          simp only [List.foldlM_cons] at hm
          obtain ⟨p1, s1', hstep, htail⟩ := sm_bind_ok hm
          rcases List.mem_cons.mp hsl with rfl | hsl'
          · obtain ⟨_, _, _, h1'⟩ := sm_bind_ok hstep
            obtain ⟨_, _, _, h2'⟩ := sm_bind_ok h1'
            obtain ⟨vl, _, h3', _⟩ := sm_bind_ok h2'
            exact ⟨vl, harg_inv sl _ _ vl h3'⟩
          · exact ih p1 s1' r sY htail sl hsl'
      intro sl hsl
      rcases List.mem_cons.mp hsl with rfl | hsl'
      · exact ⟨acc0, harg_inv sl _ _ acc0 hC⟩
      · exact hrest_arg rest (acc0, hit0) sB (v, hit) s1 hD sl hsl'
  refine ⟨hsal.1, fun sl hsl htg => ?_⟩
  obtain ⟨sv0, hsv0⟩ := hall_arg0 sl hsl
  obtain ⟨-, -, -, vc, hvc, _⟩ := sm_arg_ok ha hsv0
  have hvc_eq : valC sl = vc := by
    simp only [valC]; unfold cArg at hvc
    cases h1' : actC[sl]? with
    | none => rw [h1'] at hvc; cases hvc
    | some o => cases o with
      | none => rw [h1'] at hvc; cases hvc
      | some a =>
        rw [h1'] at hvc; dsimp only at hvc
        cases h2' : a[0]? with
        | none => rw [h2'] at hvc; cases hvc
        | some vc' =>
          rw [h2'] at hvc; simp only [pure, Except.pure] at hvc
          simp only [h1', h2']; exact Except.ok.inj hvc
  exact ⟨vc, hvc, hvc_eq ▸ hsal.2 sl hsl htg⟩

private theorem r_bind_ok {α β : Type} {a : α} {f : α → R β} :
    ((.ok a : R α) >>= f) = f a := rfl

private theorem collShuffleLaneC_shuffle_ok {c : Coll} {actC : Array (Option (Array Val))} {g W l iw : Nat}
    {ownC vC : Val} {u : UInt64} {d : Nat}
    (hck : c.kind = .shuffle ∨ c.kind = .broadcast)
    (hown : cArg actC l 0 = .ok ownC) (ha1 : cArg actC l 1 = .ok (.int iw u))
    (hd : u.toNat = d) (hdW : d < W) (hon : cOn actC (g + d) = true)
    (hv : cArg actC (g + d) 0 = .ok vC) :
    collShuffleLaneC c actC g W l = .ok { val := vC } := by
  unfold collShuffleLaneC
  rcases hck with hck | hck <;> (
    rw [hck]; dsimp only
    rw [hown, r_bind_ok, ha1, r_bind_ok]
    change (Except.ok u.toNat >>= _) = _
    rw [hd, r_bind_ok, pure_bind]
    dsimp only
    have hcond : (0 : Int) ≤ (d : Int) ∧ (d : Int) < (W : Int) ∧ cOn actC (g + (d : Int).toNat) = true := by
      rw [Int.toNat_natCast]; exact ⟨Int.natCast_nonneg d, Int.ofNat_lt.mpr hdW, hon⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Int.toNat_natCast]
    change (cArg actC (g + d) 0 >>= _) = _
    rw [hv]; rfl)

private theorem collShuffleLaneC_shuffleXor_ok {c : Coll} {actC : Array (Option (Array Val))} {g W l iw : Nat}
    {ownC vC : Val} {u : UInt64} {si : Nat}
    (hck : c.kind = .shuffleXor)
    (hown : cArg actC l 0 = .ok ownC) (ha1 : cArg actC l 1 = .ok (.int iw u))
    (hsi : (l - g) ^^^ u.toNat = si) (hsiW : si < W) (hon : cOn actC (g + si) = true)
    (hv : cArg actC (g + si) 0 = .ok vC) :
    collShuffleLaneC c actC g W l = .ok { val := vC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha1, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [r_bind_ok, hsi, pure_bind]
  dsimp only
  have hcond : (0 : Int) ≤ (si : Int) ∧ (si : Int) < (W : Int) ∧ cOn actC (g + (si : Int).toNat) = true := by
    rw [Int.toNat_natCast]; exact ⟨Int.natCast_nonneg si, Int.ofNat_lt.mpr hsiW, hon⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Int.toNat_natCast]
  change (cArg actC (g + si) 0 >>= _) = _
  rw [hv]; rfl

private theorem collShuffleLaneC_shuffleDown_in_ok {c : Coll} {actC : Array (Option (Array Val))} {g W l iw : Nat}
    {ownC vC : Val} {u : UInt64} {si : Nat}
    (hck : c.kind = .shuffleDown)
    (hown : cArg actC l 0 = .ok ownC) (ha1 : cArg actC l 1 = .ok (.int iw u))
    (hsi : (l - g) + u.toNat = si) (hsiW : si < W) (hon : cOn actC (g + si) = true)
    (hv : cArg actC (g + si) 0 = .ok vC) :
    collShuffleLaneC c actC g W l = .ok { val := vC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha1, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [r_bind_ok, hsi, ite_eq_left_of_eq_true _ _ (eq_true hsiW), pure_bind]
  dsimp only
  have hcond : (0 : Int) ≤ (si : Int) ∧ (si : Int) < (W : Int) ∧ cOn actC (g + (si : Int).toNat) = true := by
    rw [Int.toNat_natCast]; exact ⟨Int.natCast_nonneg si, Int.ofNat_lt.mpr hsiW, hon⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Int.toNat_natCast]
  change (cArg actC (g + si) 0 >>= _) = _
  rw [hv]; rfl

private theorem collShuffleLaneC_shuffleDown_out_ok {c : Coll} {actC : Array (Option (Array Val))} {g W l iw : Nat}
    {ownC : Val} {u : UInt64}
    (hck : c.kind = .shuffleDown)
    (hown : cArg actC l 0 = .ok ownC) (ha1 : cArg actC l 1 = .ok (.int iw u))
    (hout : ¬ (l - g) + u.toNat < W) :
    collShuffleLaneC c actC g W l = .ok { val := ownC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha1, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [r_bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hout)]; rfl

private theorem collShuffleLaneC_shuffleUp_in_ok {c : Coll} {actC : Array (Option (Array Val))} {g W l iw : Nat}
    {ownC vC : Val} {u : UInt64} {si : Nat}
    (hck : c.kind = .shuffleUp)
    (hown : cArg actC l 0 = .ok ownC) (ha1 : cArg actC l 1 = .ok (.int iw u))
    (hle : u.toNat ≤ l - g) (hsi : (l - g) - u.toNat = si) (hsiW : si < W)
    (hon : cOn actC (g + si) = true) (hv : cArg actC (g + si) 0 = .ok vC) :
    collShuffleLaneC c actC g W l = .ok { val := vC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha1, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [r_bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle), hsi, pure_bind]
  dsimp only
  have hcond : (0 : Int) ≤ (si : Int) ∧ (si : Int) < (W : Int) ∧ cOn actC (g + (si : Int).toNat) = true := by
    rw [Int.toNat_natCast]; exact ⟨Int.natCast_nonneg si, Int.ofNat_lt.mpr hsiW, hon⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Int.toNat_natCast]
  change (cArg actC (g + si) 0 >>= _) = _
  rw [hv]; rfl

private theorem collShuffleLaneC_shuffleUp_out_ok {c : Coll} {actC : Array (Option (Array Val))} {g W l iw : Nat}
    {ownC : Val} {u : UInt64}
    (hck : c.kind = .shuffleUp)
    (hown : cArg actC l 0 = .ok ownC) (ha1 : cArg actC l 1 = .ok (.int iw u))
    (hout : ¬ u.toNat ≤ l - g) :
    collShuffleLaneC c actC g W l = .ok { val := ownC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha1, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [r_bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hout)]; rfl

private theorem collShuffleLaneC_rotateDown_ok {c : Coll} {actC : Array (Option (Array Val))} {g W l iw : Nat}
    {ownC vC : Val} {u : UInt64} {si : Nat}
    (hck : c.kind = .rotateDown)
    (hown : cArg actC l 0 = .ok ownC) (ha1 : cArg actC l 1 = .ok (.int iw u))
    (hsi : ((l - g) + u.toNat) % W = si) (hsiW : si < W)
    (hon : cOn actC (g + si) = true) (hv : cArg actC (g + si) 0 = .ok vC) :
    collShuffleLaneC c actC g W l = .ok { val := vC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha1, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [r_bind_ok, hsi, pure_bind]
  dsimp only
  have hcond : (0 : Int) ≤ (si : Int) ∧ (si : Int) < (W : Int) ∧ cOn actC (g + (si : Int).toNat) = true := by
    rw [Int.toNat_natCast]; exact ⟨Int.natCast_nonneg si, Int.ofNat_lt.mpr hsiW, hon⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Int.toNat_natCast]
  change (cArg actC (g + si) 0 >>= _) = _
  rw [hv]; rfl

private theorem collShuffleLaneC_rotateUp_ok {c : Coll} {actC : Array (Option (Array Val))} {g W l iw : Nat}
    {ownC vC : Val} {u : UInt64} {si : Nat}
    (hck : c.kind = .rotateUp)
    (hown : cArg actC l 0 = .ok ownC) (ha1 : cArg actC l 1 = .ok (.int iw u))
    (hsi : ((l - g) + W - u.toNat % W) % W = si) (hsiW : si < W)
    (hon : cOn actC (g + si) = true) (hv : cArg actC (g + si) 0 = .ok vC) :
    collShuffleLaneC c actC g W l = .ok { val := vC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha1, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [r_bind_ok, hsi, pure_bind]
  dsimp only
  have hcond : (0 : Int) ≤ (si : Int) ∧ (si : Int) < (W : Int) ∧ cOn actC (g + (si : Int).toNat) = true := by
    rw [Int.toNat_natCast]; exact ⟨Int.natCast_nonneg si, Int.ofNat_lt.mpr hsiW, hon⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Int.toNat_natCast]
  change (cArg actC (g + si) 0 >>= _) = _
  rw [hv]; rfl

private theorem collShuffleLaneC_fillUp_ok {c : Coll} {cf : Bool} {actC : Array (Option (Array Val))}
    {g W l iw d m0 : Nat} {ownC vC : Val} {u : UInt64} {si : Int} {fill : Bool}
    (hck : c.kind = .fillUp cf)
    (hown : cArg actC l 0 = .ok ownC) (ha2 : cArg actC l 2 = .ok (.int iw u))
    (hd : u.toNat = d) (hm0 : cFillMod actC W l = .ok m0)
    (hsrc :
      let m := if m0 == 0 then W else m0
      let base := (l - g) / m * m
      let kk := (l - g) - base
      (if kk ≥ d then some (((base + kk - d : Nat) : Int), false)
       else some ((base : Int) + kk - d + m, true)) = some (si, fill))
    (hlo : 0 ≤ si) (hhi : si < W) (hon : cOn actC (g + si.toNat) = true)
    (hv : cArg actC (g + si.toNat) (if fill then 1 else 0) = .ok vC) :
    collShuffleLaneC c actC g W l = .ok { val := vC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha2, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [hd, r_bind_ok, hm0, r_bind_ok]
  dsimp only at hsrc ⊢
  simp only [↓reduceIte]; rw [hsrc, pure_bind]
  dsimp only
  simp only [hlo, hhi, hon, and_self, ↓reduceIte]
  change (cArg actC (g + si.toNat) (if fill then 1 else 0) >>= _) = _
  rw [hv]; rfl

private theorem collShuffleLaneC_fillDown_ok {c : Coll} {cf : Bool} {actC : Array (Option (Array Val))}
    {g W l iw d m0 : Nat} {ownC vC : Val} {u : UInt64} {si : Int} {fill : Bool}
    (hck : c.kind = .fillDown cf)
    (hown : cArg actC l 0 = .ok ownC) (ha2 : cArg actC l 2 = .ok (.int iw u))
    (hd : u.toNat = d) (hm0 : cFillMod actC W l = .ok m0)
    (hsrc :
      let m := if m0 == 0 then W else m0
      let base := (l - g) / m * m
      let kk := (l - g) - base
      (if kk + d < m then some (((base + kk + d : Nat) : Int), false)
       else some ((base : Int) + kk + d - m, true)) = some (si, fill))
    (hlo : 0 ≤ si) (hhi : si < W) (hon : cOn actC (g + si.toNat) = true)
    (hv : cArg actC (g + si.toNat) (if fill then 1 else 0) = .ok vC) :
    collShuffleLaneC c actC g W l = .ok { val := vC } := by
  unfold collShuffleLaneC
  rw [hck]; dsimp only
  rw [hown, r_bind_ok, ha2, r_bind_ok]
  change (Except.ok u.toNat >>= _) = _
  rw [hd, r_bind_ok, hm0, r_bind_ok]
  dsimp only at hsrc ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsrc, pure_bind]
  dsimp only
  simp only [hlo, hhi, hon, and_self, ↓reduceIte]
  change (cArg actC (g + si.toNat) (if fill then 1 else 0) >>= _) = _
  rw [hv]; rfl

private theorem fillModulo_ok {act : Array (Option (Array SV))} (hactSz : act.size = SIMD)
    {W l m0 : Nat} (hl_lt : l < SIMD) {s s2 : SS}
    (hM0 : (fillModulo act W l).run s = .ok (m0, s2)) :
    s2 = s ∧ ∀ (e : SEnv) (actC : Array (Option (Array Val))), ActOK e.V act actC →
      cFillMod actC W l = .ok m0 := by
  unfold fillModulo at hM0
  cases hactl : act[l]? with
  | none =>
    rw [hactl] at hM0; obtain ⟨rfl, rfl⟩ := sm_pure_ok hM0
    exact ⟨rfl, fun e actC ha => by
      unfold cFillMod
      have h1' := actOK_on ha l
      rw [hactl] at h1'; simp at h1'
      cases h2' : actC[l]? with
      | none => rfl
      | some o => cases o with | none => rfl | some _ => rw [h2'] at h1'; simp at h1'⟩
  | some opt => cases opt with
    | none =>
      rw [hactl] at hM0; obtain ⟨rfl, rfl⟩ := sm_pure_ok hM0
      exact ⟨rfl, fun e actC ha => by
        unfold cFillMod
        have h1' := actOK_on ha l
        rw [hactl] at h1'; simp at h1'
        cases h2' : actC[l]? with
        | none => rfl
        | some o => cases o with | none => rfl | some _ => rw [h2'] at h1'; simp at h1'⟩
    | some a =>
      rw [hactl] at hM0; dsimp only at hM0
      by_cases hgt3 : a.size > 3
      · simp only [hgt3, ↓reduceIte] at hM0
        cases ha3 : a[3]! with
        | int mw ma =>
          cases ma with
          | node _ => rw [ha3] at hM0; exact (sm_unsup_ok hM0).elim
          | imm mv =>
            rw [ha3] at hM0; dsimp only at hM0
            cases hmcond : (okW mw && decide (mv < 2 ^ mw)) with
            | false => simp only [hmcond, Bool.false_eq_true, ↓reduceIte] at hM0; exact (sm_unsup_ok hM0).elim
            | true =>
              simp only [hmcond, ↓reduceIte] at hM0
              obtain ⟨rfl, rfl⟩ := sm_pure_ok hM0
              simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hmcond
              obtain ⟨⟨hmw0, hmw64⟩, hmv_lt⟩ := hmcond
              refine ⟨rfl, fun e actC ha => ?_⟩
              unfold cFillMod
              have hszC : actC.size = SIMD := ha.2.1
              have hok := ha.2.2 l hl_lt
              rw [Array.getElem?_eq_getElem (by omega)] at hactl
              have ha_eq : act[l]'(by omega) = some a := Option.some.inj hactl
              rw [getElem!_pos act l (by omega), getElem!_pos actC l (by omega), ha_eq] at hok
              cases h2' : actC[l]'(by omega) with
              | none => rw [h2'] at hok; exact hok.elim
              | some ac =>
                rw [h2'] at hok
                have hlen : a.size = ac.size := by have := SVsOK.length hok; simpa using this
                rw [Array.getElem?_eq_getElem (by omega), h2']; dsimp only
                simp only [show ac.size > 3 by omega, ↓reduceIte]
                have hok3 := SVsOK.getElem hok 3 (by simp; omega) (by simp; omega)
                rw [getElem!_pos a 3 (by omega)] at ha3
                simp only [Array.getElem_toList, ha3] at hok3
                have hac3 : ac[3]'(by omega) = .int mw (Int.u64 ((Arg.imm m0).val e.V mw)) := hok3
                have hcarg3 : cArg actC l 3 = .ok (.int mw (Int.u64 ((Arg.imm m0).val e.V mw))) := by
                  unfold cArg
                  rw [Array.getElem?_eq_getElem (by omega : l < actC.size), h2']
                  dsimp only
                  rw [Array.getElem?_eq_getElem (by omega : 3 < ac.size), hac3]; rfl
                rw [hcarg3, r_bind_ok, index, u64_toNat hmw64]
                simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmv_lt]; rfl
        | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => rw [ha3] at hM0; exact (sm_unsup_ok hM0).elim
      · simp only [hgt3, ↓reduceIte] at hM0
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hM0
        refine ⟨rfl, fun e actC ha => ?_⟩
        unfold cFillMod
        have hszC : actC.size = SIMD := ha.2.1
        have hok := ha.2.2 l hl_lt
        rw [Array.getElem?_eq_getElem (by omega)] at hactl
        have ha_eq : act[l]'(by omega) = some a := Option.some.inj hactl
        rw [getElem!_pos act l (by omega), getElem!_pos actC l (by omega), ha_eq] at hok
        cases h2' : actC[l]'(by omega) with
        | none => rw [h2'] at hok; exact hok.elim
        | some ac =>
          rw [h2'] at hok
          have hlen : a.size = ac.size := by have := SVsOK.length hok; simpa using this
          rw [Array.getElem?_eq_getElem (by omega), h2']; dsimp only
          simp only [show ¬ ac.size > 3 by omega, ↓reduceIte]; rfl

private theorem fillRead_ok {act : Array (Option (Array SV))} {g W : Nat} {si : Int} {fill : Bool}
    {res : SV} {s s' : SS}
    (hB2' : (if (0 ≤ si && si < W && (act[g + si.toNat]?.getD none).isSome) = true then
      match act[g + si.toNat]? with
      | some (some a) => match a[if fill then 1 else 0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane"
    else unsup "SIMD shuffle_and_fill reads inactive or out-of-range lane" : SM SV).run s = .ok (res, s')) :
    s' = s ∧ 0 ≤ si ∧ si < (W : Int) ∧
    ∀ (e : SEnv) (actC : Array (Option (Array Val))), ActOK e.V act actC →
      cOn actC (g + si.toNat) = true ∧
      ∃ vC : Val, cArg actC (g + si.toNat) (if fill then 1 else 0) = .ok vC ∧ SVOK e.V res vC := by
  by_cases hsf : (0 ≤ si && si < W && (act[g + si.toNat]?.getD none).isSome) = true
  · simp only [hsf, ↓reduceIte] at hB2'
    have hsR := arg_pure_state hB2'; subst hsR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsf
    refine ⟨rfl, hsf.1.1, hsf.1.2, fun e actC ha => ?_⟩
    obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB2'
    have honC : cOn actC (g + si.toNat) = true := by
      unfold cOn; rw [← actOK_on ha]; exact hsf.2
    exact ⟨honC, vC, hvC, hokv⟩
  · simp only [hsf, ↓reduceIte] at hB2'; exact (sm_unsup_ok hB2').elim

private theorem symCollFillLane_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (_hW32 : W ≤ SIMD) (_hgW : g + W ≤ SIMD)
    {alanes : List Nat} {l : Nat} (hl_lt : l < SIMD)
    {own res : SV} {s s' : SS}
    (hOwn : (match act[l]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (own, s))
    (hck_f : (match c.kind with | .fillUp _ | .fillDown _ => true | _ => false) = true)
    (hRes : (symCollShuffleLane c act g W alanes own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  unfold symCollShuffleLane at hRes
  cases hck : c.kind with
  | fillUp cf =>
    rw [hck] at hRes; dsimp only at hRes
    obtain ⟨sv2, s1, hA2, hB1⟩ := sm_bind_ok hRes
    have hs1 := arg_pure_state hA2; subst s1
    cases sv2 with
    | int iw ia =>
      cases ia with
      | node _ => exact (sm_unsup_ok hB1).elim
      | imm d =>
        dsimp only at hB1
        cases hdcond : (okW iw && decide (d < 2 ^ iw)) with
        | false =>
          simp only [hdcond, Bool.false_eq_true, ↓reduceIte] at hB1
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
        | true =>
          simp only [hdcond, ↓reduceIte] at hB1
          simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hdcond
          obtain ⟨⟨_, hiw64⟩, hd_lt⟩ := hdcond
          obtain ⟨m0, s2, hM0, hB2⟩ := sm_bind_ok hB1
          obtain ⟨hs2, hm0C⟩ := fillModulo_ok hactSz hl_lt hM0; subst s2
          let m := if m0 == 0 then W else m0
          let base := (l - g) / m * m
          let kk := (l - g) - base
          by_cases hkk : kk ≥ d
          · have hkk' : l - g - (l - g) / (if (m0 == 0) = true then W else m0) * (if (m0 == 0) = true then W else m0) ≥ d := hkk
            simp only [hkk', ↓reduceIte] at hB2
            obtain ⟨hsR, hlo, hhi, hread⟩ := fillRead_ok (fill := false) hB2; subst hsR
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a2C, ha2C, hok2⟩ := sm_arg_ok ha hA2
            obtain ⟨honC, vC, hvC, hokv⟩ := hread e actC ha
            have ha2_eq : a2C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok2
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            exact ⟨vC, collShuffleLaneC_fillUp_ok hck hownC (ha2_eq ▸ ha2C) hd_u64 (hm0C e actC ha)
              (by dsimp only; simp only [hkk', ↓reduceIte]) hlo hhi honC hvC, hokv⟩
          · have hkk' : ¬ (l - g - (l - g) / (if (m0 == 0) = true then W else m0) * (if (m0 == 0) = true then W else m0) ≥ d) := hkk
            simp only [hkk', ↓reduceIte] at hB2
            obtain ⟨hsR, hlo, hhi, hread⟩ := fillRead_ok (fill := true) hB2; subst hsR
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a2C, ha2C, hok2⟩ := sm_arg_ok ha hA2
            obtain ⟨honC, vC, hvC, hokv⟩ := hread e actC ha
            have ha2_eq : a2C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok2
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            exact ⟨vC, collShuffleLaneC_fillUp_ok hck hownC (ha2_eq ▸ ha2C) hd_u64 (hm0C e actC ha)
              (by dsimp only; simp only [hkk', ↓reduceIte]) hlo hhi honC hvC, hokv⟩
    | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim
  | fillDown cf =>
    rw [hck] at hRes; dsimp only at hRes
    obtain ⟨sv2, s1, hA2, hB1⟩ := sm_bind_ok hRes
    have hs1 := arg_pure_state hA2; subst s1
    cases sv2 with
    | int iw ia =>
      cases ia with
      | node _ => exact (sm_unsup_ok hB1).elim
      | imm d =>
        dsimp only at hB1
        cases hdcond : (okW iw && decide (d < 2 ^ iw)) with
        | false =>
          simp only [hdcond, Bool.false_eq_true, ↓reduceIte] at hB1
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
        | true =>
          simp only [hdcond, ↓reduceIte] at hB1
          simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hdcond
          obtain ⟨⟨_, hiw64⟩, hd_lt⟩ := hdcond
          obtain ⟨m0, s2, hM0, hB2⟩ := sm_bind_ok hB1
          obtain ⟨hs2, hm0C⟩ := fillModulo_ok hactSz hl_lt hM0; subst s2
          simp only [Bool.false_eq_true, ↓reduceIte] at hB2
          let m := if m0 == 0 then W else m0
          let base := (l - g) / m * m
          let kk := (l - g) - base
          by_cases hkk : kk + d < m
          · have hkk' : l - g - (l - g) / (if (m0 == 0) = true then W else m0) * (if (m0 == 0) = true then W else m0) + d < (if (m0 == 0) = true then W else m0) := hkk
            simp only [hkk', ↓reduceIte] at hB2
            obtain ⟨hsR, hlo, hhi, hread⟩ := fillRead_ok (fill := false) hB2; subst hsR
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a2C, ha2C, hok2⟩ := sm_arg_ok ha hA2
            obtain ⟨honC, vC, hvC, hokv⟩ := hread e actC ha
            have ha2_eq : a2C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok2
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            exact ⟨vC, collShuffleLaneC_fillDown_ok hck hownC (ha2_eq ▸ ha2C) hd_u64 (hm0C e actC ha)
              (by dsimp only; simp only [hkk', ↓reduceIte]) hlo hhi honC hvC, hokv⟩
          · have hkk' : ¬ (l - g - (l - g) / (if (m0 == 0) = true then W else m0) * (if (m0 == 0) = true then W else m0) + d < (if (m0 == 0) = true then W else m0)) := hkk
            simp only [hkk', ↓reduceIte] at hB2
            obtain ⟨hsR, hlo, hhi, hread⟩ := fillRead_ok (fill := true) hB2; subst hsR
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a2C, ha2C, hok2⟩ := sm_arg_ok ha hA2
            obtain ⟨honC, vC, hvC, hokv⟩ := hread e actC ha
            have ha2_eq : a2C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok2
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            exact ⟨vC, collShuffleLaneC_fillDown_ok hck hownC (ha2_eq ▸ ha2C) hd_u64 (hm0C e actC ha)
              (by dsimp only; simp only [hkk', ↓reduceIte]) hlo hhi honC hvC, hokv⟩
    | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim
  | _ => rw [hck] at hck_f; cases hck_f

private theorem symCollShuffleLane_broadcast_eq {c : Coll} (hck : c.kind = .broadcast)
    (act : Array (Option (Array SV))) (g W : Nat) (alanes : List Nat) (own : SV) (l : Nat) :
    symCollShuffleLane c act g W alanes own l =
      symCollShuffleLane { c with kind := .shuffle } act g W alanes own l := by
  unfold symCollShuffleLane; rw [hck]

private theorem collShuffleLaneC_broadcast_eq {c : Coll} (hck : c.kind = .broadcast)
    (actC : Array (Option (Array Val))) (g W l : Nat) :
    collShuffleLaneC c actC g W l = collShuffleLaneC { c with kind := .shuffle } actC g W l := by
  unfold collShuffleLaneC; rw [hck]

private theorem symCollShuffle_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hck : c.kind = .shuffle)
    {l : Nat} {own res : SV} {s s' : SS}
    (hOwn : (match act[l]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (own, s))
    (hRes : (symCollShuffleLane c act g W (l0 :: rest) own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  unfold symCollShuffleLane at hRes
  rw [hck] at hRes; dsimp only at hRes
  obtain ⟨sv1, s1, hA1, hB1⟩ := sm_bind_ok hRes
  have hs1 := arg_pure_state hA1; subst hs1
  cases sv1 with
  | int iw ia =>
    dsimp only at hB1
    cases hokw : okW iw with
    | false =>
      simp only [hokw, Bool.false_eq_true, ↓reduceIte] at hB1
      obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
    | true =>
      simp only [hokw, ↓reduceIte] at hB1
      have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
      obtain ⟨hiw0, hiw64⟩ := hokw'
      cases ia with
      | imm d =>
        dsimp only at hB1
        by_cases hd_lt : d < 2 ^ iw
        · simp only [hd_lt, ↓reduceIte] at hB1
          by_cases hin : (d < W && (act[g + d]?.getD none).isSome) = true
          · simp only [hin, ↓reduceIte] at hB1
            have hsR := arg_pure_state hB1; subst hsR
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
            obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB1
            have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            have honC : cOn actC (g + d) = true := by
              unfold cOn; rw [← actOK_on ha]; exact hin.2
            exact ⟨vC, collShuffleLaneC_shuffle_ok (.inl hck) hownC (ha1_eq ▸ ha1C) hd_u64 hin.1 honC hvC, hokv⟩
          · simp only [hin] at hB1; exact (sm_unsup_ok hB1).elim
        · simp only [hd_lt, ↓reduceIte] at hB1
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
      | node ni =>
        dsimp only at hB1
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB1
        obtain ⟨p, s3, hSel, hD⟩ := sm_bind_ok hC
        obtain ⟨u, s4, hOb, hE⟩ := sm_bind_ok hD
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hE
        obtain ⟨leZ, hvZ⟩ := zext_toNat_u64 hiw0 hiw64 hZ
        obtain ⟨leSel, hSelOK⟩ := selectActiveLane_arg0_ok hactSz hW32 hgW hal_mem hSel
        obtain ⟨leOb, hObOK⟩ := sm_oblige_ok hOb
        refine ⟨leZ.trans (leSel.trans leOb), fun e hge actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
        have ha1_eq : a1C = .int iw (Int.u64 ((Arg.node ni).val e.V iw)) := hok1
        have hgeSel := hge.mono leOb
        have hgeZ := hgeSel.mono leSel
        obtain ⟨hhit, hval⟩ := hSelOK e hgeSel actC ha
        obtain ⟨sl, hsl, htg⟩ := hhit.mp (hObOK e hge)
        obtain ⟨vC, hvC, hokv⟩ := hval sl hsl htg
        have hsl_bd := (hal_mem sl).mp hsl
        have hd_eq : (Int.u64 ((Arg.node ni).val e.V iw)).toNat = sl - g := by
          rw [u64_toNat hiw64, ← hvZ e hgeZ, htg]
        have hsl_eq : g + (sl - g) = sl := by omega
        have honC : cOn actC (g + (sl - g)) = true := by
          rw [hsl_eq]; unfold cOn; rw [← actOK_on ha]
          simp only [Array.getElem?_eq_getElem (by omega : sl < act.size), Option.getD_some]
          rw [← getElem!_pos act sl (by omega)]; exact hsl_bd.2.2
        have hvC' : cArg actC (g + (sl - g)) 0 = .ok vC := by rwa [hsl_eq]
        exact ⟨vC, collShuffleLaneC_shuffle_ok (.inl hck) hownC (ha1_eq ▸ ha1C) hd_eq (by omega) honC hvC', hokv⟩
  | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim

private theorem symCollShuffleXor_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hck : c.kind = .shuffleXor)
    {l : Nat} (hj_lt : l - g < W)
    {own res : SV} {s s' : SS}
    (hOwn : (match act[l]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (own, s))
    (hRes : (symCollShuffleLane c act g W (l0 :: rest) own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  have hW32' : W ≤ 32 := hW32
  unfold symCollShuffleLane at hRes
  rw [hck] at hRes; dsimp only at hRes
  obtain ⟨sv1, s1, hA1, hB1⟩ := sm_bind_ok hRes
  have hs1 := arg_pure_state hA1; subst hs1
  cases sv1 with
  | int iw ia =>
    dsimp only at hB1
    cases hokw : okW iw with
    | false =>
      simp only [hokw, Bool.false_eq_true, ↓reduceIte] at hB1
      obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
    | true =>
      simp only [hokw, ↓reduceIte] at hB1
      have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
      obtain ⟨hiw0, hiw64⟩ := hokw'
      cases ia with
      | imm d =>
        dsimp only at hB1
        by_cases hd_lt : d < 2 ^ iw
        · simp only [hd_lt, ↓reduceIte] at hB1
          by_cases hin : ((l - g) ^^^ d < W && (act[g + ((l - g) ^^^ d)]?.getD none).isSome) = true
          · simp only [hin, ↓reduceIte] at hB1
            have hsR := arg_pure_state hB1; subst hsR
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
            obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB1
            have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            have honC : cOn actC (g + ((l - g) ^^^ d)) = true := by
              unfold cOn; rw [← actOK_on ha]; exact hin.2
            exact ⟨vC, collShuffleLaneC_shuffleXor_ok hck hownC (ha1_eq ▸ ha1C)
              (by rw [hd_u64]) hin.1 honC hvC, hokv⟩
          · simp only [hin, ↓reduceIte] at hB1; exact (sm_unsup_ok hB1).elim
        · simp only [hd_lt, ↓reduceIte] at hB1
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
      | node ni =>
        dsimp only at hB1
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB1
        obtain ⟨tg, s3, hXor, hD⟩ := sm_bind_ok hC
        obtain ⟨p, s4, hSel, hE⟩ := sm_bind_ok hD
        obtain ⟨u, s5, hOb, hF⟩ := sm_bind_ok hE
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hF
        obtain ⟨leZ, hvZ⟩ := zext_toNat_u64 hiw0 hiw64 hZ
        obtain ⟨hfX, hobX⟩ := sm_liftD_ok hXor
        obtain ⟨hsX, hvX⟩ := bin_val (by simp) hfX
        have leX : SLe s2 s3 := ⟨hsX, fun q hq => hobX ▸ hq⟩
        obtain ⟨leSel, hSelOK⟩ := selectActiveLane_arg0_ok hactSz hW32 hgW hal_mem hSel
        obtain ⟨leOb, hObOK⟩ := sm_oblige_ok hOb
        refine ⟨leZ.trans (leX.trans (leSel.trans leOb)), fun e hge actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
        have ha1_eq : a1C = .int iw (Int.u64 ((Arg.node ni).val e.V iw)) := hok1
        have hgeSel := hge.mono leOb
        have hgeX := hgeSel.mono leSel
        have hgeZ := hgeX.mono leX
        obtain ⟨hhit, hval⟩ := hSelOK e hgeSel actC ha
        obtain ⟨sl, hsl, htg⟩ := hhit.mp (hObOK e hge)
        obtain ⟨vC, hvC, hokv⟩ := hval sl hsl htg
        have hsl_bd := (hal_mem sl).mp hsl
        have htg_eq : (l - g) ^^^ (Int.u64 ((Arg.node ni).val e.V iw)).toNat = sl - g := by
          rw [u64_toNat hiw64, ← hvZ e hgeZ, ← htg, hvX e.V e.m0 e.mf hgeX.1, Node.sem, BitVec.toNat_xor]
          simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l - g < 2 ^ 64)]
        have hsl_eq : g + (sl - g) = sl := by omega
        have honC : cOn actC (g + (sl - g)) = true := by
          rw [hsl_eq]; unfold cOn; rw [← actOK_on ha]
          simp only [Array.getElem?_eq_getElem (by omega : sl < act.size), Option.getD_some]
          rw [← getElem!_pos act sl (by omega)]; exact hsl_bd.2.2
        have hvC' : cArg actC (g + (sl - g)) 0 = .ok vC := by rwa [hsl_eq]
        exact ⟨vC, collShuffleLaneC_shuffleXor_ok hck hownC (ha1_eq ▸ ha1C)
          htg_eq (by omega) honC hvC', hokv⟩
  | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim

private theorem symCollShuffleDown_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hck : c.kind = .shuffleDown)
    {l : Nat} (hj_lt : l - g < W)
    {own res : SV} {s s' : SS}
    (hOwn : (match act[l]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (own, s))
    (hRes : (symCollShuffleLane c act g W (l0 :: rest) own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  have hW32' : W ≤ 32 := hW32
  unfold symCollShuffleLane at hRes
  rw [hck] at hRes; dsimp only at hRes
  obtain ⟨sv1, s1, hA1, hB1⟩ := sm_bind_ok hRes
  have hs1 := arg_pure_state hA1; subst hs1
  cases sv1 with
  | int iw ia =>
    dsimp only at hB1
    cases hokw : okW iw with
    | false =>
      simp only [hokw, Bool.false_eq_true, ↓reduceIte] at hB1
      obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
    | true =>
      simp only [hokw, ↓reduceIte] at hB1
      have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
      obtain ⟨hiw0, hiw64⟩ := hokw'
      cases ia with
      | imm d =>
        dsimp only at hB1
        by_cases hd_lt : d < 2 ^ iw
        · simp only [hd_lt, ↓reduceIte] at hB1
          by_cases hin : (l - g) + d < W
          · simp only [hin, ↓reduceIte] at hB1
            by_cases hon' : (act[g + (l - g) + d]?.getD none).isSome = true
            · simp only [hon', ↓reduceIte] at hB1
              have hsR := arg_pure_state hB1; subst hsR
              refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
              obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
              obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
              obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB1
              have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
              have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
                rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
              have honC : cOn actC (g + ((l - g) + d)) = true := by
                rw [← Nat.add_assoc]; unfold cOn; rw [← actOK_on ha]; exact hon'
              exact ⟨vC, collShuffleLaneC_shuffleDown_in_ok hck hownC (ha1_eq ▸ ha1C)
                (by rw [hd_u64]) hin honC (by rw [← Nat.add_assoc]; exact hvC), hokv⟩
            · simp only [hon', ↓reduceIte] at hB1; exact (sm_unsup_ok hB1).elim
          · simp only [hin, ↓reduceIte] at hB1
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hB1
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, hokOwn⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
            have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            exact ⟨ownC, collShuffleLaneC_shuffleDown_out_ok hck hownC (ha1_eq ▸ ha1C)
              (by rw [hd_u64]; exact hin), hokOwn⟩
        · simp only [hd_lt, ↓reduceIte] at hB1
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
      | node ni =>
        dsimp only at hB1
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB1
        obtain ⟨inR, s3, hCmp, hD⟩ := sm_bind_ok hC
        obtain ⟨tg, s4, hAdd, hE⟩ := sm_bind_ok hD
        obtain ⟨p, s5, hSel, hF⟩ := sm_bind_ok hE
        obtain ⟨impA, s6, hImp, hG⟩ := sm_bind_ok hF
        obtain ⟨u, s7, hOb, hIte⟩ := sm_bind_ok hG
        obtain ⟨leZ, hvZ⟩ := zext_toNat_u64 hiw0 hiw64 hZ
        obtain ⟨hfC, hobC⟩ := sm_liftD_ok hCmp
        obtain ⟨hsC, hvC'⟩ := cmp_val (by simp) hfC
        have leC : SLe s2 s3 := ⟨hsC, fun q hq => hobC ▸ hq⟩
        obtain ⟨hfA, hobA⟩ := sm_liftD_ok hAdd
        obtain ⟨hsA, hvA⟩ := bin_val (by simp) hfA
        have leA : SLe s3 s4 := ⟨hsA, fun q hq => hobA ▸ hq⟩
        obtain ⟨leSel, hSelOK⟩ := selectActiveLane_arg0_ok hactSz hW32 hgW hal_mem hSel
        obtain ⟨leImp, hImpOK⟩ := sm_imp_ok hImp
        obtain ⟨leOb, hObOK⟩ := sm_oblige_ok hOb
        have leIte : SLe s7 s' := (iteSV_ok_side (e := ⟨fun _ => { w := 1, bv := 0#1 }, fun _ => 0, fun _ => 0⟩) true hIte).1
        refine ⟨leZ.trans (leC.trans (leA.trans (leSel.trans (leImp.trans (leOb.trans leIte))))), fun e hge actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, hokOwn⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
        have ha1_eq : a1C = .int iw (Int.u64 ((Arg.node ni).val e.V iw)) := hok1
        have hgeOb := hge.mono leIte
        have hgeImp := hgeOb.mono leOb
        have hgeSel := hgeImp.mono leImp
        have hgeAdd := hgeSel.mono leSel
        have hgeCmp := hgeAdd.mono leA
        have hgeZ := hgeCmp.mono leC
        have hd_eq : (Int.u64 ((Arg.node ni).val e.V iw)).toNat = (idx64.val e.V 64).toNat := by
          rw [u64_toNat hiw64, hvZ e hgeZ]
        have hinR_iff : holds e.V inR ↔ (l - g) + (idx64.val e.V 64).toNat < W := by
          simp only [holds, hvC' e.V e.m0 e.mf hgeCmp.1, Node.sem]
          have himm : ((Arg.imm (W - (l - g))).val e.V 64).toNat = W - (l - g) := by
            simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          simp only [BitVec.ult, himm]
          cases hdec : decide ((idx64.val e.V 64).toNat < W - (l - g)) with
          | true => have hlt := of_decide_eq_true hdec; simp; omega
          | false => have hge' := of_decide_eq_false hdec; simp; omega
        by_cases hin : (l - g) + (idx64.val e.V 64).toNat < W
        · have htrue : holds e.V inR := hinR_iff.mpr hin
          have hhit_h : holds e.V p.2 := (hImpOK e hgeImp).mp (hObOK e hgeOb) htrue
          obtain ⟨hhit, hval⟩ := hSelOK e hgeSel actC ha
          obtain ⟨sl, hsl, htg⟩ := hhit.mp hhit_h
          obtain ⟨vC, hvC, hokv⟩ := hval sl hsl htg
          have hsl_bd := (hal_mem sl).mp hsl
          have hsum_eq : (l - g) + (Int.u64 ((Arg.node ni).val e.V iw)).toNat = sl - g := by
            rw [hd_eq]
            have hlg : ((Arg.imm (l - g)).val e.V 64).toNat = l - g := by
              simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            rw [← htg, hvA e.V e.m0 e.mf hgeAdd.1, Node.sem, BitVec.toNat_add, hlg]
            exact (Nat.mod_eq_of_lt (by omega)).symm
          have hsl_eq : g + (sl - g) = sl := by omega
          have honC : cOn actC (g + (sl - g)) = true := by
            rw [hsl_eq]; unfold cOn; rw [← actOK_on ha]
            simp only [Array.getElem?_eq_getElem (by omega : sl < act.size), Option.getD_some]
            rw [← getElem!_pos act sl (by omega)]; exact hsl_bd.2.2
          have hvC' : cArg actC (g + (sl - g)) 0 = .ok vC := by rwa [hsl_eq]
          exact ⟨vC, collShuffleLaneC_shuffleDown_in_ok hck hownC (ha1_eq ▸ ha1C)
            hsum_eq (by omega) honC hvC', iteSV_ok_left hIte hge htrue hokv⟩
        · have hfalse : ¬ holds e.V inR := fun h => hin (hinR_iff.mp h)
          exact ⟨ownC, collShuffleLaneC_shuffleDown_out_ok hck hownC (ha1_eq ▸ ha1C)
            (by rw [hd_eq]; exact hin), iteSV_ok_right hIte hge hfalse hokOwn⟩
  | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim

private theorem symCollShuffleUp_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hck : c.kind = .shuffleUp)
    {l : Nat} (hj_lt : l - g < W)
    {own res : SV} {s s' : SS}
    (hOwn : (match act[l]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (own, s))
    (hRes : (symCollShuffleLane c act g W (l0 :: rest) own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  have hW32' : W ≤ 32 := hW32
  unfold symCollShuffleLane at hRes
  rw [hck] at hRes; dsimp only at hRes
  obtain ⟨sv1, s1, hA1, hB1⟩ := sm_bind_ok hRes
  have hs1 := arg_pure_state hA1; subst hs1
  cases sv1 with
  | int iw ia =>
    dsimp only at hB1
    cases hokw : okW iw with
    | false =>
      simp only [hokw, Bool.false_eq_true, ↓reduceIte] at hB1
      obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
    | true =>
      simp only [hokw, ↓reduceIte] at hB1
      have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
      obtain ⟨hiw0, hiw64⟩ := hokw'
      cases ia with
      | imm d =>
        dsimp only at hB1
        by_cases hd_lt : d < 2 ^ iw
        · simp only [hd_lt, ↓reduceIte] at hB1
          by_cases hin : d ≤ l - g
          · simp only [hin, ↓reduceIte] at hB1
            by_cases hon' : (act[g + (l - g - d)]?.getD none).isSome = true
            · simp only [hon', ↓reduceIte] at hB1
              have hsR := arg_pure_state hB1; subst hsR
              refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
              obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
              obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
              obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB1
              have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
              have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
                rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
              have honC : cOn actC (g + (l - g - d)) = true := by
                unfold cOn; rw [← actOK_on ha]; exact hon'
              exact ⟨vC, collShuffleLaneC_shuffleUp_in_ok hck hownC (ha1_eq ▸ ha1C)
                (by rw [hd_u64]; exact hin) (by rw [hd_u64]) (by omega) honC hvC, hokv⟩
            · simp only [hon', ↓reduceIte] at hB1; exact (sm_unsup_ok hB1).elim
          · simp only [hin, ↓reduceIte] at hB1
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hB1
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, hokOwn⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
            have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            exact ⟨ownC, collShuffleLaneC_shuffleUp_out_ok hck hownC (ha1_eq ▸ ha1C)
              (by rw [hd_u64]; exact hin), hokOwn⟩
        · simp only [hd_lt, ↓reduceIte] at hB1
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
      | node ni =>
        dsimp only at hB1
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB1
        obtain ⟨inR, s3, hCmp, hD⟩ := sm_bind_ok hC
        obtain ⟨tg, s4, hSub, hE⟩ := sm_bind_ok hD
        obtain ⟨p, s5, hSel, hF⟩ := sm_bind_ok hE
        obtain ⟨impA, s6, hImp, hG⟩ := sm_bind_ok hF
        obtain ⟨u, s7, hOb, hIte⟩ := sm_bind_ok hG
        obtain ⟨leZ, hvZ⟩ := zext_toNat_u64 hiw0 hiw64 hZ
        obtain ⟨hfC, hobC⟩ := sm_liftD_ok hCmp
        obtain ⟨hsC, hvC'⟩ := cmp_val (by simp) hfC
        have leC : SLe s2 s3 := ⟨hsC, fun q hq => hobC ▸ hq⟩
        obtain ⟨hfS, hobS⟩ := sm_liftD_ok hSub
        obtain ⟨hsS, hvS⟩ := bin_val (by simp) hfS
        have leS : SLe s3 s4 := ⟨hsS, fun q hq => hobS ▸ hq⟩
        obtain ⟨leSel, hSelOK⟩ := selectActiveLane_arg0_ok hactSz hW32 hgW hal_mem hSel
        obtain ⟨leImp, hImpOK⟩ := sm_imp_ok hImp
        obtain ⟨leOb, hObOK⟩ := sm_oblige_ok hOb
        have leIte : SLe s7 s' := (iteSV_ok_side (e := ⟨fun _ => { w := 1, bv := 0#1 }, fun _ => 0, fun _ => 0⟩) true hIte).1
        refine ⟨leZ.trans (leC.trans (leS.trans (leSel.trans (leImp.trans (leOb.trans leIte))))), fun e hge actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, hokOwn⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
        have ha1_eq : a1C = .int iw (Int.u64 ((Arg.node ni).val e.V iw)) := hok1
        have hgeOb := hge.mono leIte
        have hgeImp := hgeOb.mono leOb
        have hgeSel := hgeImp.mono leImp
        have hgeSub := hgeSel.mono leSel
        have hgeCmp := hgeSub.mono leS
        have hgeZ := hgeCmp.mono leC
        have hd_eq : (Int.u64 ((Arg.node ni).val e.V iw)).toNat = (idx64.val e.V 64).toNat := by
          rw [u64_toNat hiw64, hvZ e hgeZ]
        have hinR_iff : holds e.V inR ↔ (idx64.val e.V 64).toNat ≤ l - g := by
          simp only [holds, hvC' e.V e.m0 e.mf hgeCmp.1, Node.sem]
          have himm : ((Arg.imm (l - g)).val e.V 64).toNat = l - g := by
            simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          simp only [BitVec.ule, himm]
          cases hdec : decide ((idx64.val e.V 64).toNat ≤ l - g) with
          | true => have hle' := of_decide_eq_true hdec; simp; exact hle'
          | false => have hgt' := of_decide_eq_false hdec; simp; omega
        by_cases hin : (idx64.val e.V 64).toNat ≤ l - g
        · have htrue : holds e.V inR := hinR_iff.mpr hin
          have hhit_h : holds e.V p.2 := (hImpOK e hgeImp).mp (hObOK e hgeOb) htrue
          obtain ⟨hhit, hval⟩ := hSelOK e hgeSel actC ha
          obtain ⟨sl, hsl, htg⟩ := hhit.mp hhit_h
          obtain ⟨vC, hvC, hokv⟩ := hval sl hsl htg
          have hsl_bd := (hal_mem sl).mp hsl
          have hdiff_eq : (l - g) - (Int.u64 ((Arg.node ni).val e.V iw)).toNat = sl - g := by
            rw [hd_eq]
            have hlg : ((Arg.imm (l - g)).val e.V 64).toNat = l - g := by
              simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hlt64 := (idx64.val e.V 64).isLt
            rw [← htg, hvS e.V e.m0 e.mf hgeSub.1, Node.sem, BitVec.toNat_sub, hlg]
            have haux : ∀ (a b : Nat), b ≤ a → a < 2 ^ 64 → (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
              intro a b hba ha
              rw [show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            exact (haux (l - g) (idx64.val e.V 64).toNat hin (by omega)).symm
          have hsl_eq : g + (sl - g) = sl := by omega
          have honC : cOn actC (g + (sl - g)) = true := by
            rw [hsl_eq]; unfold cOn; rw [← actOK_on ha]
            simp only [Array.getElem?_eq_getElem (by omega : sl < act.size), Option.getD_some]
            rw [← getElem!_pos act sl (by omega)]; exact hsl_bd.2.2
          have hvC' : cArg actC (g + (sl - g)) 0 = .ok vC := by rwa [hsl_eq]
          exact ⟨vC, collShuffleLaneC_shuffleUp_in_ok hck hownC (ha1_eq ▸ ha1C)
            (by rw [hd_eq]; exact hin) hdiff_eq (by omega) honC hvC',
            iteSV_ok_left hIte hge htrue hokv⟩
        · have hfalse : ¬ holds e.V inR := fun h => hin (hinR_iff.mp h)
          exact ⟨ownC, collShuffleLaneC_shuffleUp_out_ok hck hownC (ha1_eq ▸ ha1C)
            (by rw [hd_eq]; exact hin), iteSV_ok_right hIte hge hfalse hokOwn⟩
  | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim

private theorem symCollRotateDown_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW0 : 0 < W) (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hck : c.kind = .rotateDown)
    {l : Nat} (hj_lt : l - g < W)
    {own res : SV} {s s' : SS}
    (hOwn : (match act[l]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (own, s))
    (hRes : (symCollShuffleLane c act g W (l0 :: rest) own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  have hW32' : W ≤ 32 := hW32
  unfold symCollShuffleLane at hRes
  rw [hck] at hRes; dsimp only at hRes
  obtain ⟨sv1, s1, hA1, hB1⟩ := sm_bind_ok hRes
  have hs1 := arg_pure_state hA1; subst hs1
  cases sv1 with
  | int iw ia =>
    dsimp only at hB1
    cases hokw : okW iw with
    | false =>
      simp only [hokw, Bool.false_eq_true, ↓reduceIte] at hB1
      obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
    | true =>
      simp only [hokw, ↓reduceIte] at hB1
      have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
      obtain ⟨hiw0, hiw64⟩ := hokw'
      cases ia with
      | imm d =>
        dsimp only at hB1
        by_cases hd_lt : d < 2 ^ iw
        · simp only [hd_lt, ↓reduceIte] at hB1
          by_cases hon' : (act[g + (l - g + d) % W]?.getD none).isSome = true
          · simp only [hon', ↓reduceIte] at hB1
            have hsR := arg_pure_state hB1; subst hsR
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
            obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB1
            have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            have honC : cOn actC (g + (l - g + d) % W) = true := by
              unfold cOn; rw [← actOK_on ha]; exact hon'
            exact ⟨vC, collShuffleLaneC_rotateDown_ok hck hownC (ha1_eq ▸ ha1C)
              (by rw [hd_u64]) (Nat.mod_lt _ hW0) honC hvC, hokv⟩
          · simp only [hon', ↓reduceIte] at hB1; exact (sm_unsup_ok hB1).elim
        · simp only [hd_lt, ↓reduceIte] at hB1
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
      | node ni =>
        dsimp only at hB1
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB1
        obtain ⟨rem, s3, hRem, hD⟩ := sm_bind_ok hC
        obtain ⟨sum, s4, hSum, hE⟩ := sm_bind_ok hD
        obtain ⟨tg, s5, hTg, hF⟩ := sm_bind_ok hE
        obtain ⟨p, s6, hSel, hG⟩ := sm_bind_ok hF
        obtain ⟨u, s7, hOb, hPut'⟩ := sm_bind_ok hG
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hPut'
        obtain ⟨leZ, hvZ⟩ := zext_toNat_u64 hiw0 hiw64 hZ
        obtain ⟨hfR, hobR⟩ := sm_liftD_ok hRem
        obtain ⟨hsR', hvR⟩ := bin_val (by simp) hfR
        have leR : SLe s2 s3 := ⟨hsR', fun q hq => hobR ▸ hq⟩
        obtain ⟨hfS, hobS⟩ := sm_liftD_ok hSum
        obtain ⟨hsS, hvS⟩ := bin_val (by simp) hfS
        have leS : SLe s3 s4 := ⟨hsS, fun q hq => hobS ▸ hq⟩
        obtain ⟨hfT, hobT⟩ := sm_liftD_ok hTg
        obtain ⟨hsT, hvT⟩ := bin_val (by simp) hfT
        have leT : SLe s4 s5 := ⟨hsT, fun q hq => hobT ▸ hq⟩
        obtain ⟨leSel, hSelOK⟩ := selectActiveLane_arg0_ok hactSz hW32 hgW hal_mem hSel
        obtain ⟨leOb, hObOK⟩ := sm_oblige_ok hOb
        refine ⟨leZ.trans (leR.trans (leS.trans (leT.trans (leSel.trans leOb)))), fun e hge actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
        have ha1_eq : a1C = .int iw (Int.u64 ((Arg.node ni).val e.V iw)) := hok1
        have hgeSel := hge.mono leOb
        have hgeT := hgeSel.mono leSel
        have hgeS := hgeT.mono leT
        have hgeR := hgeS.mono leS
        have hgeZ := hgeR.mono leR
        obtain ⟨hhit, hval⟩ := hSelOK e hgeSel actC ha
        obtain ⟨sl, hsl, htg⟩ := hhit.mp (hObOK e hge)
        obtain ⟨vC, hvC, hokv⟩ := hval sl hsl htg
        have hsl_bd := (hal_mem sl).mp hsl
        have hW64 : ((Arg.imm W).val e.V 64).toNat = W := by
          simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hrem_eq : (rem.val e.V 64).toNat = (idx64.val e.V 64).toNat % W := by
          rw [hvR e.V e.m0 e.mf hgeR.1]; dsimp only [Node.sem]
          change ((idx64.val e.V 64) % ((Arg.imm W).val e.V 64)).toNat = _
          rw [BitVec.toNat_umod, hW64]
        have hsum_eq : (sum.val e.V 64).toNat = (l - g) + (idx64.val e.V 64).toNat % W := by
          have hlt1 : (idx64.val e.V 64).toNat % W < W := Nat.mod_lt _ hW0
          have hlg : ((Arg.imm (l - g)).val e.V 64).toNat = l - g := by
            simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [hvS e.V e.m0 e.mf hgeS.1]; dsimp only [Node.sem]
          rw [BitVec.toNat_add, hrem_eq, hlg]
          exact Nat.mod_eq_of_lt (by omega)
        have hrot_eq : ((l - g) + (Int.u64 ((Arg.node ni).val e.V iw)).toNat) % W = sl - g := by
          rw [u64_toNat hiw64, ← hvZ e hgeZ,
            show ((l - g) + (idx64.val e.V 64).toNat) % W = ((l - g) + (idx64.val e.V 64).toNat % W) % W by
              rw [Nat.add_mod, Nat.add_mod (l - g), Nat.mod_mod],
            show ((l - g) + (idx64.val e.V 64).toNat % W) % W = (tg.val e.V 64).toNat by
              rw [hvT e.V e.m0 e.mf hgeT.1]; dsimp only [Node.sem]
              change _ = ((sum.val e.V 64) % ((Arg.imm W).val e.V 64)).toNat
              rw [BitVec.toNat_umod, hW64, hsum_eq], htg]
        have hsl_eq : g + (sl - g) = sl := by omega
        have honC : cOn actC (g + (sl - g)) = true := by
          rw [hsl_eq]; unfold cOn; rw [← actOK_on ha]
          simp only [Array.getElem?_eq_getElem (by omega : sl < act.size), Option.getD_some]
          rw [← getElem!_pos act sl (by omega)]; exact hsl_bd.2.2
        have hvC' : cArg actC (g + (sl - g)) 0 = .ok vC := by rwa [hsl_eq]
        exact ⟨vC, collShuffleLaneC_rotateDown_ok hck hownC (ha1_eq ▸ ha1C)
          hrot_eq (by omega) honC hvC', hokv⟩
  | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim

private theorem symCollRotateUp_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW0 : 0 < W) (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hck : c.kind = .rotateUp)
    {l : Nat} (hj_lt : l - g < W)
    {own res : SV} {s s' : SS}
    (hOwn : (match act[l]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (own, s))
    (hRes : (symCollShuffleLane c act g W (l0 :: rest) own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  have hW32' : W ≤ 32 := hW32
  unfold symCollShuffleLane at hRes
  rw [hck] at hRes; dsimp only at hRes
  obtain ⟨sv1, s1, hA1, hB1⟩ := sm_bind_ok hRes
  have hs1 := arg_pure_state hA1; subst hs1
  cases sv1 with
  | int iw ia =>
    dsimp only at hB1
    cases hokw : okW iw with
    | false =>
      simp only [hokw, Bool.false_eq_true, ↓reduceIte] at hB1
      obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
    | true =>
      simp only [hokw, ↓reduceIte] at hB1
      have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
      obtain ⟨hiw0, hiw64⟩ := hokw'
      cases ia with
      | imm d =>
        dsimp only at hB1
        by_cases hd_lt : d < 2 ^ iw
        · simp only [hd_lt, ↓reduceIte] at hB1
          by_cases hon' : (act[g + (l - g + W - d % W) % W]?.getD none).isSome = true
          · simp only [hon', ↓reduceIte] at hB1
            have hsR := arg_pure_state hB1; subst hsR
            refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
            obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
            obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
            obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB1
            have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
            have hd_u64 : (Int.u64 ((Arg.imm d).val e.V iw)).toNat = d := by
              rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
            have honC : cOn actC (g + (l - g + W - d % W) % W) = true := by
              unfold cOn; rw [← actOK_on ha]; exact hon'
            exact ⟨vC, collShuffleLaneC_rotateUp_ok hck hownC (ha1_eq ▸ ha1C)
              (by rw [hd_u64]) (Nat.mod_lt _ hW0) honC hvC, hokv⟩
          · simp only [hon', ↓reduceIte] at hB1; exact (sm_unsup_ok hB1).elim
        · simp only [hd_lt, ↓reduceIte] at hB1
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB1; exact (sm_unsup_ok h1').elim
      | node ni =>
        dsimp only at hB1
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB1
        obtain ⟨rem, s3, hRem, hD⟩ := sm_bind_ok hC
        obtain ⟨diff, s4, hDiff, hE⟩ := sm_bind_ok hD
        obtain ⟨tg, s5, hTg, hF⟩ := sm_bind_ok hE
        obtain ⟨p, s6, hSel, hG⟩ := sm_bind_ok hF
        obtain ⟨u, s7, hOb, hPut'⟩ := sm_bind_ok hG
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hPut'
        obtain ⟨leZ, hvZ⟩ := zext_toNat_u64 hiw0 hiw64 hZ
        obtain ⟨hfR, hobR⟩ := sm_liftD_ok hRem
        obtain ⟨hsR', hvR⟩ := bin_val (by simp) hfR
        have leR : SLe s2 s3 := ⟨hsR', fun q hq => hobR ▸ hq⟩
        obtain ⟨hfD, hobD⟩ := sm_liftD_ok hDiff
        obtain ⟨hsD, hvD⟩ := bin_val (by simp) hfD
        have leD : SLe s3 s4 := ⟨hsD, fun q hq => hobD ▸ hq⟩
        obtain ⟨hfT, hobT⟩ := sm_liftD_ok hTg
        obtain ⟨hsT, hvT⟩ := bin_val (by simp) hfT
        have leT : SLe s4 s5 := ⟨hsT, fun q hq => hobT ▸ hq⟩
        obtain ⟨leSel, hSelOK⟩ := selectActiveLane_arg0_ok hactSz hW32 hgW hal_mem hSel
        obtain ⟨leOb, hObOK⟩ := sm_oblige_ok hOb
        refine ⟨leZ.trans (leR.trans (leD.trans (leT.trans (leSel.trans leOb)))), fun e hge actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
        have ha1_eq : a1C = .int iw (Int.u64 ((Arg.node ni).val e.V iw)) := hok1
        have hgeSel := hge.mono leOb
        have hgeT := hgeSel.mono leSel
        have hgeD := hgeT.mono leT
        have hgeR := hgeD.mono leD
        have hgeZ := hgeR.mono leR
        obtain ⟨hhit, hval⟩ := hSelOK e hgeSel actC ha
        obtain ⟨sl, hsl, htg⟩ := hhit.mp (hObOK e hge)
        obtain ⟨vC, hvC, hokv⟩ := hval sl hsl htg
        have hsl_bd := (hal_mem sl).mp hsl
        have hW64 : ((Arg.imm W).val e.V 64).toNat = W := by
          simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hrem_eq : (rem.val e.V 64).toNat = (idx64.val e.V 64).toNat % W := by
          rw [hvR e.V e.m0 e.mf hgeR.1]; dsimp only [Node.sem]
          change ((idx64.val e.V 64) % ((Arg.imm W).val e.V 64)).toNat = _
          rw [BitVec.toNat_umod, hW64]
        have hdiff_eq : (diff.val e.V 64).toNat = (l - g) + W - (idx64.val e.V 64).toNat % W := by
          have hlt1 : (idx64.val e.V 64).toNat % W < W := Nat.mod_lt _ hW0
          have hlgW : ((Arg.imm (l - g + W)).val e.V 64).toNat = l - g + W := by
            simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [hvD e.V e.m0 e.mf hgeD.1]; dsimp only [Node.sem]
          rw [BitVec.toNat_sub, hrem_eq, hlgW]
          rw [show 2 ^ 64 - (idx64.val e.V 64).toNat % W + (l - g + W) =
            2 ^ 64 + (l - g + W - (idx64.val e.V 64).toNat % W) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hrot_eq : ((l - g) + W - (Int.u64 ((Arg.node ni).val e.V iw)).toNat % W) % W = sl - g := by
          rw [u64_toNat hiw64, ← hvZ e hgeZ,
            show ((l - g) + W - (idx64.val e.V 64).toNat % W) % W = (tg.val e.V 64).toNat by
              rw [hvT e.V e.m0 e.mf hgeT.1]; dsimp only [Node.sem]
              change _ = ((diff.val e.V 64) % ((Arg.imm W).val e.V 64)).toNat
              rw [BitVec.toNat_umod, hW64, hdiff_eq], htg]
        have hsl_eq : g + (sl - g) = sl := by omega
        have honC : cOn actC (g + (sl - g)) = true := by
          rw [hsl_eq]; unfold cOn; rw [← actOK_on ha]
          simp only [Array.getElem?_eq_getElem (by omega : sl < act.size), Option.getD_some]
          rw [← getElem!_pos act sl (by omega)]; exact hsl_bd.2.2
        have hvC' : cArg actC (g + (sl - g)) 0 = .ok vC := by rwa [hsl_eq]
        exact ⟨vC, collShuffleLaneC_rotateUp_ok hck hownC (ha1_eq ▸ ha1C)
          hrot_eq (by omega) honC hvC', hokv⟩
  | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim

private theorem symCollShuffleLane_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW0 : 0 < W) (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hshuf_true : (match c.kind with
      | .sync | .mma _ | .reduce _ _ | .scan _ _ _ | .any | .all
      | .ballot _ | .activeMask _ | .isFirst | .broadcastFirst => false
      | _ => true) = true)
    {l : Nat} (hl_lt : l < SIMD) (hj_lt : l - g < W)
    {own res : SV} {s s' : SS}
    (hOwn : (match act[l]? with
      | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
      | _ => unsup "operand of an inactive lane" : SM SV).run s = .ok (own, s))
    (hRes : (symCollShuffleLane c act g W (l0 :: rest) own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  cases hck : c.kind with
  | sync | mma _ | reduce _ _ | scan _ _ _ | any | all
  | ballot _ | activeMask _ | isFirst | broadcastFirst =>
    rw [hck] at hshuf_true; cases hshuf_true
  | shuffle => exact symCollShuffle_ok hactSz hW32 hgW hal_mem hck hOwn hRes
  | broadcast =>
    rw [symCollShuffleLane_broadcast_eq hck] at hRes
    obtain ⟨hle, hok⟩ := symCollShuffle_ok hactSz hW32 hgW hal_mem rfl hOwn hRes
    refine ⟨hle, fun e hge actC ha => ?_⟩
    rw [collShuffleLaneC_broadcast_eq hck]
    exact hok e hge actC ha
  | shuffleXor => exact symCollShuffleXor_ok hactSz hW32 hgW hal_mem hck hj_lt hOwn hRes
  | shuffleDown => exact symCollShuffleDown_ok hactSz hW32 hgW hal_mem hck hj_lt hOwn hRes
  | shuffleUp => exact symCollShuffleUp_ok hactSz hW32 hgW hal_mem hck hj_lt hOwn hRes
  | rotateDown => exact symCollRotateDown_ok hactSz hW0 hW32 hgW hal_mem hck hj_lt hOwn hRes
  | rotateUp => exact symCollRotateUp_ok hactSz hW0 hW32 hgW hal_mem hck hj_lt hOwn hRes
  | fillUp _ | fillDown _ => exact symCollFillLane_ok hactSz hW32 hgW hl_lt hOwn (by rw [hck]) hRes

private theorem symCollXsBuild_ok {act : Array (Option (Array SV))} {g W : Nat}
    {xs : List (Option SV)} {ss s1 : SS}
    (hm : ((List.range W).mapM fun j =>
      if (act[g + j]?.getD none).isSome then
        some <$> (match act[g + j]? with
          | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
          | _ => unsup "operand of an inactive lane")
      else pure none).run ss = .ok (xs, s1)) :
    SLe ss s1 ∧ xs.length = W ∧
    ∀ (e : SEnv) (actC : Array (Option (Array Val))), ActOK e.V act actC →
      ∃ xsC : Array (Option Val),
        ((Array.range W).mapM (m := R) fun j =>
          if cOn actC (g + j) then some <$> cArg actC (g + j) 0 else pure none) = Except.ok xsC ∧
        xsC.size = W ∧
        ∀ j < W, OptSVOK e.V xs.toArray[j]! xsC[j]! := by
  let fC (actC : Array (Option (Array Val))) (j : Nat) : R (Option Val) :=
    if cOn actC (g + j) then some <$> cArg actC (g + j) 0 else pure none
  obtain ⟨le1, hxLen, hxMap⟩ := sm_mapM_ok hm
    (fun j res _ => ∀ (e : SEnv) (actC : Array (Option (Array Val))), ActOK e.V act actC →
      ∃ rC : Option Val, fC actC j = Except.ok rC ∧ OptSVOK e.V res rC)
    (fun _ _ _ _ hp _ => hp)
    (fun j _ s0 res _ _ hstep => by
      by_cases honj : (act[g + j]?.getD none).isSome = true
      · simp only [honj, ↓reduceIte] at hstep
        have hmap_run : ∀ (m : SM SV), (some <$> m).run s0 =
            match m.run s0 with
            | Except.error err => Except.error err
            | Except.ok (a, s1) => Except.ok (some a, s1) := fun m => by
          simp only [Functor.map, StateT.map, StateT.run, bind, Except.bind, pure, Except.pure]
          cases m s0 <;> rfl
        rw [hmap_run] at hstep
        cases harg : (match act[g + j]? with
          | some (some a) => match a[0]? with | some v => pure v | none => unsup "missing collective operand"
          | _ => unsup "operand of an inactive lane" : SM SV).run s0 with
        | error e => rw [harg] at hstep; cases hstep
        | ok p =>
          rw [harg] at hstep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hstep)
          have hsA := arg_pure_state harg
          refine ⟨by rw [hsA]; exact SLe.refl _, fun e actC ha => ?_⟩
          obtain ⟨-, -, -, vc, hvc, hokv⟩ := sm_arg_ok ha harg
          have honC : cOn actC (g + j) = true := by
            unfold cOn; rw [← actOK_on ha]; exact honj
          refine ⟨some vc, ?_, hokv⟩
          dsimp only [fC]; rw [ite_eq_left_of_eq_true _ _ (eq_true honC)]
          simp only [Functor.map, Except.map, hvc]
      · have honf : (act[g + j]?.getD none).isSome = false := by
          cases hx : (act[g + j]?.getD none).isSome with | false => rfl | true => exact absurd hx honj
        simp only [honf, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hstep
        refine ⟨SLe.refl _, fun e actC ha => ?_⟩
        have honC : cOn actC (g + j) = false := by
          unfold cOn; rw [← actOK_on ha]; exact honf
        refine ⟨none, ?_, trivial⟩
        dsimp only [fC]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [honC]; decide))]; rfl)
  have hxLen' : xs.length = W := by simpa using hxLen
  refine ⟨le1, hxLen', fun e actC ha => ?_⟩
  have hmap : ∀ (l : List Nat) (hin : ∀ j ∈ l, j < W),
      ∃ lC : List (Option Val),
        l.mapM (fC actC) = Except.ok lC ∧
        lC.length = l.length ∧
        ∀ k (h1 : k < l.length) (h2 : k < lC.length),
          OptSVOK e.V xs.toArray[l[k]]! lC[k] := by
    intro l; induction l with
    | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | cons j l ih =>
      intro hin
      have hj : j < W := hin j (.head _)
      obtain ⟨rc, hrc, hokc⟩ := hxMap j (by omega) (by simp; exact hj) e actC ha
      simp only [List.getElem_range] at hrc hokc
      obtain ⟨lC, hlC, hlCLen, hrest⟩ := ih fun x hx => hin x (.tail _ hx)
      refine ⟨rc :: lC, ?_, by simp [hlCLen], fun k h1 h2 => ?_⟩
      · rw [List.mapM_cons, hrc]; dsimp only [bind, Except.bind]; rw [hlC]; rfl
      · cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [getElem!_pos xs.toArray j (by simp [hxLen']; exact hj), List.getElem_toArray]
          exact hokc
        | succ k => exact hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  obtain ⟨lC, hlC, hlCLen, hrest⟩ := hmap (List.range W) (fun j hj => List.mem_range.mp hj)
  refine ⟨lC.toArray, by rw [Array.mapM_eq_mapM_toList, Array.toList_range, hlC]; rfl,
    by simp [hlCLen], fun j hj => ?_⟩
  have := hrest j (by simp; exact hj) (by simp [hlCLen]; exact hj)
  simp only [List.getElem_range] at this
  rwa [getElem!_pos lC.toArray j (by simp [hlCLen]; exact hj), List.getElem_toArray]

private theorem symCollSubgroup_anyAll_loop_ok {act : Array (Option (Array SV))}
    {lanes : List Nat} {isAll : Bool} {r : Arg} {ss ss' : SS}
    (h1 : (lanes.foldlM (m := SM) (fun acc l => do
      let .int w x ← symArg act l 0 | unsup "SIMD vote operand"
      unless okW w do unsup "SIMD vote width"
      let b ← not1 (← eqN w x (.imm 0))
      if isAll = true then and1 acc b else liftD (·.or1 acc b)) (Arg.imm (if isAll = true then 1 else 0))).run ss = .ok (r, ss')) :
    SLe ss ss' ∧
    ∀ (e : SEnv), Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ rC : Bool,
        (lanes.foldlM (m := R) (fun accC l => do
          let b ← truthy (← cArg actC l 0)
          pure (if isAll = true then accC && b else accC || b)) isAll) = Except.ok rC ∧
        (holds e.V r ↔ rC = true) := by
  have hfold := sm_foldlM_ok lanes
    (fun done acc s => ∀ (e : SEnv), Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ rC : Bool,
        (done.foldlM (m := R) (fun accC l => do
          let b ← truthy (← cArg actC l 0)
          pure (if isAll = true then accC && b else accC || b)) isAll) = Except.ok rC ∧
        (holds e.V acc ↔ rC = true))
    (fun done l rtail acc s acc1 s' _ hinv hst => by
      obtain ⟨(sv : SV), sA, hA, hB⟩ := sm_bind_ok hst
      cases sv with
      | int w x =>
        cases hokw : okW w with
        | false =>
          simp only [hokw, Bool.false_eq_true, ↓reduceIte] at hB
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB; exact (sm_unsup_ok h1').elim
        | true =>
          simp only [hokw, ↓reduceIte] at hB
          have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
          obtain ⟨hw0, hw64⟩ := hokw'
          obtain ⟨eq0, sB, hEq, hC⟩ := sm_bind_ok hB
          obtain ⟨bA, sC, hNot, hD⟩ := sm_bind_ok hC
          obtain ⟨hfEq, hobEq⟩ := sm_liftD_ok hEq
          obtain ⟨hsEq, hvEq⟩ := eq_val hfEq
          obtain ⟨hfNot, hobNot⟩ := sm_liftD_ok hNot
          obtain ⟨hsNot, hvNot⟩ := not1_val hfNot
          have hsA := arg_pure_state hA; subst sA
          have leAB : SLe s sC := ⟨hsEq.trans hsNot, fun q hq => hobNot ▸ hobEq ▸ hq⟩
          have hcomb : SLe sC s' ∧ ∀ e, Good e s' →
              (holds e.V acc1 ↔ if isAll = true then holds e.V acc ∧ holds e.V bA else holds e.V acc ∨ holds e.V bA) := by
            cases isAll with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hD ⊢
              exact sm_or1_ok hD
            | true =>
              simp only [↓reduceIte] at hD ⊢
              obtain ⟨hf, hob⟩ := sm_liftD_ok hD
              obtain ⟨hs, hv⟩ := and1_val hf
              exact ⟨⟨hs, fun q hq => hob ▸ hq⟩, fun e hg => hv e.V e.m0 e.mf hg.1⟩
          obtain ⟨leC, hvComb⟩ := hcomb
          refine ⟨leAB.trans leC, fun e hge actC ha => ?_⟩
          obtain ⟨-, -, -, vc, hvc, hokv⟩ := sm_arg_ok ha hA
          have hvc_eq : vc = .int w (Int.u64 (x.val e.V w)) := hokv
          obtain ⟨rC, hrC, hrIff⟩ := hinv e (hge.mono (leAB.trans leC)) actC ha
          have hb_iff : holds e.V bA ↔ (Int.u64 (x.val e.V w) != 0) = true := by
            have hgeC := hge.mono leC
            have hgeB := hgeC.mono ⟨hsNot, fun q hq => hobNot ▸ hq⟩
            rw [hvNot e.V e.m0 e.mf hgeC.1, hvEq e.V e.m0 e.mf hgeB.1]
            have h0 : ((Arg.imm 0).val e.V w) = 0#w := rfl
            rw [h0]
            simp only [bne_iff_ne, ne_eq]
            constructor
            · intro hne he
              apply hne; apply BitVec.eq_of_toNat_eq
              have := congrArg UInt64.toNat he
              rwa [u64_toNat hw64] at this
            · intro hne he; rw [he] at hne; exact hne (by apply UInt64.toNat_inj.mp; rw [u64_toNat hw64]; rfl)
          refine ⟨if isAll = true then rC && (Int.u64 (x.val e.V w) != 0) else rC || (Int.u64 (x.val e.V w) != 0), ?_, ?_⟩
          · rw [List.foldlM_append, hrC, r_bind_ok, List.foldlM_cons, hvc, hvc_eq, r_bind_ok]
            simp only [List.foldlM_nil, bind_pure, truthy, pure_bind]; rfl
          · rw [hvComb e hge, hrIff, hb_iff]
            cases isAll <;> simp
      | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB).elim)
    lanes [] _ ss r ss' rfl
    (fun _ _ _ _ => ⟨isAll, rfl, by cases isAll <;> simp [holds, Arg.val]⟩)
    h1
  simpa only [List.nil_append] using hfold

private theorem symCollSubgroup_activeMask_loop_ok {act : Array (Option (Array SV))}
    {g W w : Nat} (hW32 : W ≤ SIMD) (hw64 : w ≤ 64)
    {lanes : List Nat} (hl_sub : ∀ l ∈ lanes, g ≤ l ∧ l < g + W)
    {bits : Arg} {ss ss' : SS}
    (h1 : (lanes.foldlM (m := SM) (fun acc l =>
      bin .or w acc (.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))) (Arg.imm 0)).run ss = .ok (bits, ss')) :
    SLe ss ss' ∧
    ∀ (e : SEnv), Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ bC : UInt64,
        (lanes.foldlM (m := R) (fun (b : UInt64) l => do
          let onBit ← if CollKind.activeMask w == CollKind.activeMask w then pure true else truthy (← cArg actC l 0)
          if onBit then pure (b ||| ((1 : UInt64) <<< (l - g).toUInt64))
          else pure b) (0 : UInt64)) = Except.ok bC ∧
        Int.u64 (bits.val e.V w) = bC &&& mask w := by
  have hW32' : W ≤ 32 := hW32
  have hfold := sm_foldlM_ok lanes
    (fun done acc s => ∀ (e : SEnv), Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ bC : UInt64,
        (done.foldlM (m := R) (fun (b : UInt64) l => do
          let onBit ← if CollKind.activeMask w == CollKind.activeMask w then pure true else truthy (← cArg actC l 0)
          if onBit then pure (b ||| ((1 : UInt64) <<< (l - g).toUInt64))
          else pure b) (0 : UInt64)) = Except.ok bC ∧
        Int.u64 (acc.val e.V w) = bC &&& mask w)
    (fun done l rtail acc s acc1 s' hdone hinv hst => by
      have hl_in : l ∈ lanes := by rw [← hdone]; exact List.mem_append_right _ (.head _)
      have hl_bd : l - g < 32 := by have := hl_sub l hl_in; omega
      have hbit_eq : ((((1 : UInt64) <<< (l - g).toUInt64) &&& mask w)).toNat = ((1 : Nat) <<< (l - g)) % 2 ^ w := by
        rw [Sem.toNat_and_mask _ _ hw64, UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : l - g < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : l - g < 64), Nat.shiftLeft_eq, Nat.one_mul]
        have hlt64 : 2 ^ (l - g) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [Nat.mod_eq_of_lt hlt64]
      obtain ⟨hf, hob⟩ := sm_liftD_ok hst
      obtain ⟨hs, hv⟩ := bin_val (by simp) hf
      refine ⟨⟨hs, fun q hq => hob ▸ hq⟩, fun e hge actC ha => ?_⟩
      obtain ⟨bC, hbC, hbEq⟩ := hinv e (hge.mono ⟨hs, fun q hq => hob ▸ hq⟩) actC ha
      refine ⟨bC ||| ((1 : UInt64) <<< (l - g).toUInt64), ?_, ?_⟩
      · rw [List.foldlM_append, hbC, r_bind_ok, List.foldlM_cons]
        have hself : (CollKind.activeMask w == CollKind.activeMask w) = true := beq_self_eq_true _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hself), pure_bind]; rfl
      · apply UInt64.toNat_inj.mp
        rw [u64_toNat hw64, hv e.V e.m0 e.mf hge.1, Node.sem, BitVec.toNat_or]
        have hdist : (bC ||| ((1 : UInt64) <<< (l - g).toUInt64)) &&& mask w =
            (bC &&& mask w) ||| (((1 : UInt64) <<< (l - g).toUInt64) &&& mask w) := by
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_and, UInt64.toNat_or]
          exact Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_right]
        rw [hdist, UInt64.toNat_or, ← u64_toNat hw64, hbEq, hbit_eq]
        simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_mod])
    lanes [] (.imm 0) ss bits ss' rfl
    (fun _ _ _ _ => ⟨0, rfl, by apply UInt64.toNat_inj.mp; rw [u64_toNat hw64]; simp [Arg.val]⟩)
    h1
  simpa only [List.nil_append] using hfold

private theorem symCollSubgroup_ballot_loop_ok {act : Array (Option (Array SV))}
    {g W w : Nat} (hW32 : W ≤ SIMD) (hw64 : w ≤ 64)
    {lanes : List Nat} (hl_sub : ∀ l ∈ lanes, g ≤ l ∧ l < g + W)
    {bits : Arg} {ss ss' : SS}
    (h1 : (lanes.foldlM (m := SM) (fun acc l => do
      let .int aw x ← symArg act l 0 | unsup "SIMD ballot operand"
      unless okW aw do unsup "SIMD ballot operand width"
      let b ← not1 (← eqN aw x (.imm 0))
      let withBit ← bin .or w acc (.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))
      ite w b withBit acc) (Arg.imm 0)).run ss = .ok (bits, ss')) :
    SLe ss ss' ∧
    ∀ (e : SEnv), Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ bC : UInt64,
        (lanes.foldlM (m := R) (fun (b : UInt64) l => do
          let onBit ← if CollKind.ballot w == CollKind.activeMask w then pure true else truthy (← cArg actC l 0)
          if onBit then pure (b ||| ((1 : UInt64) <<< (l - g).toUInt64))
          else pure b) (0 : UInt64)) = Except.ok bC ∧
        Int.u64 (bits.val e.V w) = bC &&& mask w := by
  have hW32' : W ≤ 32 := hW32
  have hba_ne : (CollKind.ballot w == CollKind.activeMask w) = false := rfl
  have hfold := sm_foldlM_ok lanes
    (fun done acc s => ∀ (e : SEnv), Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ bC : UInt64,
        (done.foldlM (m := R) (fun (b : UInt64) l => do
          let onBit ← if CollKind.ballot w == CollKind.activeMask w then pure true else truthy (← cArg actC l 0)
          if onBit then pure (b ||| ((1 : UInt64) <<< (l - g).toUInt64))
          else pure b) (0 : UInt64)) = Except.ok bC ∧
        Int.u64 (acc.val e.V w) = bC &&& mask w)
    (fun done l rtail acc s acc1 s' hdone hinv hst => by
      have hl_in : l ∈ lanes := by rw [← hdone]; exact List.mem_append_right _ (.head _)
      have hl_bd : l - g < 32 := by have := hl_sub l hl_in; omega
      have hbit_eq : ((((1 : UInt64) <<< (l - g).toUInt64) &&& mask w)).toNat = ((1 : Nat) <<< (l - g)) % 2 ^ w := by
        rw [Sem.toNat_and_mask _ _ hw64, UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : l - g < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : l - g < 64), Nat.shiftLeft_eq, Nat.one_mul]
        have hlt64 : 2 ^ (l - g) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [Nat.mod_eq_of_lt hlt64]
      obtain ⟨(sv : SV), sA, hA, hB⟩ := sm_bind_ok hst
      cases sv with
      | int aw x =>
        dsimp only at hB
        cases hokaw : okW aw with
        | false =>
          simp only [hokaw, Bool.false_eq_true, ↓reduceIte] at hB
          obtain ⟨_, _, h1', _⟩ := sm_bind_ok hB; exact (sm_unsup_ok h1').elim
        | true =>
          simp only [hokaw, ↓reduceIte] at hB
          have hokaw' := hokaw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokaw'
          obtain ⟨haw0, haw64⟩ := hokaw'
          obtain ⟨eq0, sB, hEq, hC⟩ := sm_bind_ok hB
          obtain ⟨bA, sC, hNot, hD⟩ := sm_bind_ok hC
          obtain ⟨wb, sD, hOr, hIte⟩ := sm_bind_ok hD
          obtain ⟨hfEq, hobEq⟩ := sm_liftD_ok hEq
          obtain ⟨hsEq, hvEq⟩ := eq_val hfEq
          obtain ⟨hfNot, hobNot⟩ := sm_liftD_ok hNot
          obtain ⟨hsNot, hvNot⟩ := not1_val hfNot
          obtain ⟨hfOr, hobOr⟩ := sm_liftD_ok hOr
          obtain ⟨hsOr, hvOr⟩ := bin_val (by simp) hfOr
          obtain ⟨hfIte, hobIte⟩ := sm_liftD_ok hIte
          obtain ⟨hsIte, hvIte⟩ := ite_val hfIte
          have hsA := arg_pure_state hA; subst sA
          have leAll : SLe s s' := ⟨hsEq.trans (hsNot.trans (hsOr.trans hsIte)),
            fun q hq => hobIte ▸ hobOr ▸ hobNot ▸ hobEq ▸ hq⟩
          refine ⟨leAll, fun e hge actC ha => ?_⟩
          obtain ⟨-, -, -, vc, hvc, hokv⟩ := sm_arg_ok ha hA
          have hvc_eq : vc = .int aw (Int.u64 (x.val e.V aw)) := hokv
          obtain ⟨bC, hbC, hbEq⟩ := hinv e (hge.mono leAll) actC ha
          have hgeOr := hge.mono ⟨hsIte, fun q hq => hobIte ▸ hq⟩
          have hgeNot := hgeOr.mono ⟨hsOr, fun q hq => hobOr ▸ hq⟩
          have hgeEq := hgeNot.mono ⟨hsNot, fun q hq => hobNot ▸ hq⟩
          have hnz_iff : holds e.V bA ↔ (Int.u64 (x.val e.V aw) != 0) = true := by
            rw [hvNot e.V e.m0 e.mf hgeNot.1, hvEq e.V e.m0 e.mf hgeEq.1]
            have h0 : ((Arg.imm 0).val e.V aw) = 0#aw := rfl
            rw [h0]
            simp only [bne_iff_ne, ne_eq]
            constructor
            · intro hne he
              apply hne; apply BitVec.eq_of_toNat_eq
              have := congrArg UInt64.toNat he
              rwa [u64_toNat haw64] at this
            · intro hne he; rw [he] at hne; exact hne (by apply UInt64.toNat_inj.mp; rw [u64_toNat haw64]; rfl)
          cases hv_nz : (Int.u64 (x.val e.V aw) != 0) with
          | true =>
            have hba : (bA.val e.V 1).getLsbD 0 = true := hnz_iff.mpr hv_nz
            refine ⟨bC ||| ((1 : UInt64) <<< (l - g).toUInt64), ?_, ?_⟩
            · rw [List.foldlM_append, hbC, r_bind_ok, List.foldlM_cons]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hba_ne]; decide)), hvc, hvc_eq, r_bind_ok]
              simp only [List.foldlM_nil, bind_pure, truthy, hv_nz, r_bind_ok, ↓reduceIte]; rfl
            · apply UInt64.toNat_inj.mp
              rw [u64_toNat hw64, hvIte e.V e.m0 e.mf hge.1, hba, Bool.cond_true,
                hvOr e.V e.m0 e.mf hgeOr.1, Node.sem, BitVec.toNat_or]
              have hdist : (bC ||| ((1 : UInt64) <<< (l - g).toUInt64)) &&& mask w =
                  (bC &&& mask w) ||| (((1 : UInt64) <<< (l - g).toUInt64) &&& mask w) := by
                apply UInt64.toNat_inj.mp
                simp only [UInt64.toNat_and, UInt64.toNat_or]
                exact Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_right]
              rw [hdist, UInt64.toNat_or, ← u64_toNat hw64, hbEq, hbit_eq]
              simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_mod]
          | false =>
            have hba : (bA.val e.V 1).getLsbD 0 = false := by
              cases hx : (bA.val e.V 1).getLsbD 0 with
              | false => rfl
              | true => have := hnz_iff.mp hx; rw [hv_nz] at this; cases this
            refine ⟨bC, ?_, ?_⟩
            · rw [List.foldlM_append, hbC, r_bind_ok, List.foldlM_cons]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hba_ne]; decide)), hvc, hvc_eq, r_bind_ok]
              simp only [List.foldlM_nil, bind_pure, truthy, hv_nz, r_bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl
            · rw [hvIte e.V e.m0 e.mf hge.1, hba, Bool.cond_false]; exact hbEq
      | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB).elim)
    lanes [] (.imm 0) ss bits ss' rfl
    (fun _ _ _ _ => ⟨0, rfl, by apply UInt64.toNat_inj.mp; rw [u64_toNat hw64]; simp [Arg.val]⟩)
    h1
  simpa only [List.nil_append] using hfold

private theorem symCollSubgroup_shuffle_loop_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW0 : 0 < W) (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hshuf_true : (match c.kind with
      | .sync | .mma _ | .reduce _ _ | .scan _ _ _ | .any | .all
      | .ballot _ | .activeMask _ | .isFirst | .broadcastFirst => false
      | _ => true) = true)
    {outs outs' : Array SV} (hoSz : outs.size = SIMD) {ss ss' : SS}
    (hfold_shuf : ((l0 :: rest).foldlM (symCollShuffleStep c act g W (l0 :: rest)) outs).run ss = .ok (outs', ss')) :
    SLe ss ss' ∧ outs'.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∀ outsC : Array Out, outsC.size = SIMD →
        ∃ outsC1 : Array Out,
          ((l0 :: rest).foldlM (fun oC l => do pure (oC.set! l (← collShuffleLaneC c actC g W l))) outsC) = .ok outsC1 ∧
          outsC1.size = SIMD ∧
          ∀ l < SIMD,
            if l ∈ l0 :: rest then
              outsC1[l]!.inactive = false ∧ outsC1[l]!.approx = false ∧ SVOK e.V outs'[l]! outsC1[l]!.val
            else outs'[l]! = outs[l]! ∧ outsC1[l]! = outsC[l]! := by
  have hfold := sm_foldlM_ok (l0 :: rest)
    (fun done acc s => acc.size = SIMD ∧
      ∀ e, Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        ∀ outsC : Array Out, outsC.size = SIMD →
          ∃ outsC1 : Array Out,
            (done.foldlM (fun oC l => do pure (oC.set! l (← collShuffleLaneC c actC g W l))) outsC) = .ok outsC1 ∧
            outsC1.size = SIMD ∧
            ∀ l < SIMD,
              if l ∈ done then
                outsC1[l]!.inactive = false ∧ outsC1[l]!.approx = false ∧ SVOK e.V acc[l]! outsC1[l]!.val
              else acc[l]! = outs[l]! ∧ outsC1[l]! = outsC[l]!)
    (fun done l rtail acc s acc1 s' hdone hinv hst => by
      unfold symCollShuffleStep at hst
      have hl_in : l ∈ l0 :: rest := by rw [← hdone]; exact List.mem_append_right _ (.head _)
      have hl_bd := (hal_mem l).mp hl_in
      have hl_lt : l < SIMD := by omega
      have hj_lt : l - g < W := by omega
      obtain ⟨haccSz, hprev⟩ := hinv
      obtain ⟨own, sA, hOwn, hB⟩ := sm_bind_ok hst
      have hsA := arg_pure_state hOwn; subst sA
      obtain ⟨res, sR, hRes, hPut⟩ := sm_bind_ok hB
      obtain ⟨rfl, rfl⟩ := sm_pure_ok hPut
      obtain ⟨leR, hLaneOK⟩ := symCollShuffleLane_ok hactSz hW0 hW32 hgW hal_mem hshuf_true hl_lt hj_lt hOwn hRes
      refine ⟨leR, by rw [Array.set!, Array.size_setIfInBounds, haccSz], fun e hge actC ha outsC hoCSz => ?_⟩
      obtain ⟨oC1, hoC1, hoC1Sz, hoC1OK⟩ := hprev e (hge.mono leR) actC ha outsC hoCSz
      obtain ⟨vC, hvC, hokv⟩ := hLaneOK e hge actC ha
      refine ⟨oC1.set! l { val := vC }, ?_, by rw [Array.set!, Array.size_setIfInBounds, hoC1Sz], fun lx hlx => ?_⟩
      · rw [List.foldlM_append, hoC1, r_bind_ok, List.foldlM_cons, hvC, r_bind_ok, pure_bind]; rfl
      · have hlx1 : lx < (acc.set! l res).size := by rw [Array.set!, Array.size_setIfInBounds, haccSz]; exact hlx
        have hlx2 : lx < (oC1.set! l { val := vC }).size := by rw [Array.set!, Array.size_setIfInBounds, hoC1Sz]; exact hlx
        rw [getElem!_pos (acc.set! l res) lx hlx1, getElem!_pos (oC1.set! l { val := vC }) lx hlx2]
        by_cases hlxl : lx = l
        · subst hlxl
          have hin : lx ∈ done ++ [lx] := List.mem_append_right _ (.head _)
          simp only [hin, ↓reduceIte, Array.set!, Array.getElem_setIfInBounds_self]
          exact ⟨trivial, trivial, hokv⟩
        · have hne : l ≠ lx := fun h => hlxl h.symm
          rw [show (acc.set! l res)[lx]'hlx1 = acc[lx]'(by omega) by
            simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : lx < acc.size) hne]]
          rw [show (oC1.set! l { val := vC })[lx]'hlx2 = oC1[lx]'(by omega) by
            simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : lx < oC1.size) hne]]
          rw [← getElem!_pos acc lx (by omega), ← getElem!_pos oC1 lx (by omega)]
          have hin_iff : (lx ∈ done ++ [l]) ↔ lx ∈ done := by simp [hlxl]
          have hprev_lx := hoC1OK lx hlx
          by_cases hdin : lx ∈ done
          · simp only [hin_iff.mpr hdin, hdin, ↓reduceIte] at hprev_lx ⊢; exact hprev_lx
          · simp only [show ¬ (lx ∈ done ++ [l]) by rw [hin_iff]; exact hdin, hdin, ↓reduceIte] at hprev_lx ⊢; exact hprev_lx)
    (l0 :: rest) [] outs ss outs' ss' rfl
    ⟨hoSz, fun _ _ _ _ outsC hoCSz => ⟨outsC, rfl, hoCSz, fun _ _ => by simp⟩⟩
    hfold_shuf
  simpa only [List.nil_append] using hfold

private theorem symCollSubgroup_shuf_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW0 : 0 < W) (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hshuf_true : (match c.kind with
      | .sync | .mma _ | .reduce _ _ | .scan _ _ _ | .any | .all
      | .ballot _ | .activeMask _ | .isFirst | .broadcastFirst => false
      | _ => true) = true)
    {outs outs' : Array SV} (hoSz : outs.size = SIMD) {ss ss' : SS}
    (hfold_shuf : ((l0 :: rest).foldlM (symCollShuffleStep c act g W (l0 :: rest)) outs).run ss = .ok (outs', ss'))
    (hcollC : ∀ (e : SEnv) (actC : Array (Option (Array Val))) (outsC : Array Out), ActOK e.V act actC →
      collSubgroupC c actC g W outsC =
        (l0 :: rest).foldlM (fun oC l => do pure (oC.set! l (← collShuffleLaneC c actC g W l))) outsC) :
    SLe ss ss' ∧ outs'.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∀ outsC : Array Out, outsC.size = SIMD →
      ∃ outsC' : Array Out, collSubgroupC c actC g W outsC = .ok outsC' ∧
        outsC'.size = SIMD ∧
        ∀ l < SIMD,
          if g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true then
            (c.kind = .sync ∧ outs'[l]! = outs[l]! ∧ outsC'[l]! = outsC[l]!) ∨
            (outsC'[l]!.inactive = false ∧ outsC'[l]!.approx = false ∧ SVOK e.V outs'[l]! outsC'[l]!.val)
          else outs'[l]! = outs[l]! ∧ outsC'[l]! = outsC[l]! := by
  obtain ⟨le1, ho'Sz, hres⟩ := symCollSubgroup_shuffle_loop_ok hactSz hW0 hW32 hgW hal_mem hshuf_true hoSz hfold_shuf
  refine ⟨le1, ho'Sz, fun e hge actC ha outsC hoCSz => ?_⟩
  obtain ⟨outsC', hoC', hoC'Sz, hoC'OK⟩ := hres e hge actC ha outsC hoCSz
  refine ⟨outsC', (hcollC e actC outsC ha).trans hoC', hoC'Sz, fun l hl => ?_⟩
  by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
  · have hmem : l ∈ l0 :: rest := (hal_mem l).mpr hcond
    have h1' := hoC'OK l hl
    simp only [hcond, hmem, ↓reduceIte] at h1' ⊢
    exact .inr h1'
  · have hnot : l ∉ l0 :: rest := fun hm => hcond ((hal_mem l).mp hm)
    have h1' := hoC'OK l hl
    simp only [hcond, hnot, ↓reduceIte] at h1' ⊢
    exact h1'

private theorem symCollSubgroup_redScan_ok {c : Coll} {act : Array (Option (Array SV))}
    {g W : Nat} (hpowW : ∃ m, W = 2 ^ m) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    {op : RedOp} {s : Bool} {scan : Option Bool}
    {outs outs' : Array SV} (hoSz : outs.size = SIMD) {ss ss' : SS}
    (h : (do
      let xs ← (List.range W).mapM fun j =>
        if (act[g + j]?.getD none).isSome then some <$> symArg act (g + j) 0 else pure none
      let rs ← symReduceGroup op s c.ftz scan xs.toArray
      pure ((l0 :: rest).foldl (fun o l => o.set! l rs[l - g]!) outs) : SM (Array SV)).run ss = .ok (outs', ss'))
    (hcollC : ∀ (e : SEnv) (actC : Array (Option (Array Val))) (outsC : Array Out), ActOK e.V act actC →
      collSubgroupC c actC g W outsC = (do
        let xs ← (Array.range W).mapM (m := R) fun j => if cOn actC (g + j) then some <$> cArg actC (g + j) 0 else pure none
        let rs ← reduceGroup op s c.ftz scan xs
        pure ((l0 :: rest).foldl (fun o l => o.set! l rs[l - g]!) outsC))) :
    SLe ss ss' ∧ outs'.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∀ outsC : Array Out, outsC.size = SIMD →
      ∃ outsC' : Array Out, collSubgroupC c actC g W outsC = .ok outsC' ∧
        outsC'.size = SIMD ∧
        ∀ l < SIMD,
          if g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true then
            (c.kind = .sync ∧ outs'[l]! = outs[l]! ∧ outsC'[l]! = outsC[l]!) ∨
            (outsC'[l]!.inactive = false ∧ outsC'[l]!.approx = false ∧ SVOK e.V outs'[l]! outsC'[l]!.val)
          else outs'[l]! = outs[l]! ∧ outsC'[l]! = outsC[l]! := by
  have hal_lt : ∀ l ∈ l0 :: rest, l < SIMD := fun l hl => by have := (hal_mem l).mp hl; omega
  obtain ⟨xs, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨rs, s2, h3, h4⟩ := sm_bind_ok h2
  obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
  obtain ⟨le1, hxLen, hxsC⟩ := symCollXsBuild_ok h1
  obtain ⟨le2, _, hrsOK⟩ := symReduceGroup_ok (by obtain ⟨m, hm⟩ := hpowW; exact ⟨m, by simp [hxLen, hm]⟩) h3
  refine ⟨le1.trans le2, by rw [foldl_set!_size, hoSz], fun e hge actC ha outsC hoCSz => ?_⟩
  obtain ⟨xsC, hmapC, hxsCSz, hxsCOK⟩ := hxsC e actC ha
  obtain ⟨rsC, hredC, _, hrsCOK⟩ := hrsOK e hge xsC (by simp [hxLen, hxsCSz]) (by
    intro j hj; simp [hxLen] at hj; exact hxsCOK j hj)
  refine ⟨(l0 :: rest).foldl (fun o l => o.set! l rsC[l - g]!) outsC, ?_,
    by rw [foldl_set!_size, hoCSz], fun l hl => ?_⟩
  · rw [hcollC e actC outsC ha, hmapC, r_bind_ok, hredC]; rfl
  · rw [foldl_set!_get! _ _ outs (fun x hx => by rw [hoSz]; exact hal_lt x hx) l (by omega),
      foldl_set!_get! _ _ outsC (fun x hx => by rw [hoCSz]; exact hal_lt x hx) l (by omega)]
    by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
    · have hmem : l ∈ l0 :: rest := (hal_mem l).mpr hcond
      simp only [hcond, hmem, ↓reduceIte]
      have := hrsCOK (l - g) (by simp [hxLen]; omega)
      exact .inr ⟨this.2.1, this.2.2, this.1⟩
    · have hnot : l ∉ l0 :: rest := fun hm => hcond ((hal_mem l).mp hm)
      simp only [hcond, hnot, ↓reduceIte]; exact ⟨trivial, trivial⟩

private theorem symCollSubgroup_anyAll_ok {c : Coll} {act : Array (Option (Array SV))}
    {g W : Nat} (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    (hck : c.kind = .any ∨ c.kind = .all)
    {outs outs' : Array SV} (hoSz : outs.size = SIMD) {ss ss' : SS}
    (h : (do
      let isAll := c.kind == .all
      let r ← (l0 :: rest).foldlM (m := SM) (fun acc l => do
        let .int w x ← symArg act l 0 | unsup "SIMD vote operand"
        unless okW w do unsup "SIMD vote width"
        let b ← not1 (← eqN w x (.imm 0))
        if isAll = true then and1 acc b else liftD (·.or1 acc b)) (Arg.imm (if isAll = true then 1 else 0))
      pure ((l0 :: rest).foldl (fun o l => o.set! l (.int 1 r)) outs) : SM (Array SV)).run ss = .ok (outs', ss'))
    (hcollC : ∀ (e : SEnv) (actC : Array (Option (Array Val))) (outsC : Array Out), ActOK e.V act actC →
      collSubgroupC c actC g W outsC = (do
        let r ← (l0 :: rest).foldlM (m := R) (fun acc l => do
          let b ← truthy (← cArg actC l 0)
          pure (if c.kind == .all then acc && b else acc || b)) (c.kind == .all)
        pure ((l0 :: rest).foldl (fun o l => o.set! l { val := .int 1 (if r then 1 else 0) }) outsC))) :
    SLe ss ss' ∧ outs'.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∀ outsC : Array Out, outsC.size = SIMD →
      ∃ outsC' : Array Out, collSubgroupC c actC g W outsC = .ok outsC' ∧
        outsC'.size = SIMD ∧
        ∀ l < SIMD,
          if g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true then
            (c.kind = .sync ∧ outs'[l]! = outs[l]! ∧ outsC'[l]! = outsC[l]!) ∨
            (outsC'[l]!.inactive = false ∧ outsC'[l]!.approx = false ∧ SVOK e.V outs'[l]! outsC'[l]!.val)
          else outs'[l]! = outs[l]! ∧ outsC'[l]! = outsC[l]! := by
  have hal_lt : ∀ l ∈ l0 :: rest, l < SIMD := fun l hl => by have := (hal_mem l).mp hl; omega
  obtain ⟨r, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
  obtain ⟨le1, hres⟩ := symCollSubgroup_anyAll_loop_ok (isAll := c.kind == .all) h1
  refine ⟨le1, by rw [foldl_set!_size, hoSz], fun e hge actC ha outsC hoCSz => ?_⟩
  obtain ⟨rC, hrC, hrIff⟩ := hres e hge actC ha
  refine ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := .int 1 (if rC then 1 else 0) }) outsC, ?_,
    by rw [foldl_set!_size, hoCSz], fun l hl => ?_⟩
  · rw [hcollC e actC outsC ha, hrC]; rfl
  · rw [foldl_set!_get! _ _ outs (fun x hx => by rw [hoSz]; exact hal_lt x hx) l (by omega),
      foldl_set!_get! _ _ outsC (fun x hx => by rw [hoCSz]; exact hal_lt x hx) l (by omega)]
    by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
    · have hmem : l ∈ l0 :: rest := (hal_mem l).mpr hcond
      simp only [hcond, hmem, ↓reduceIte]
      refine .inr ⟨trivial, trivial, ?_⟩
      show Val.int 1 (if rC then 1 else 0) = Val.int 1 (Int.u64 (r.val e.V 1))
      congr 1; apply UInt64.toNat_inj.mp
      rw [u64_toNat (by omega)]
      cases hrC' : rC with
      | true =>
        have hh : (r.val e.V 1).getLsbD 0 = true := hrIff.mpr hrC'
        have hlt := (r.val e.V 1).isLt
        simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq] at hh
        change 1 = (r.val e.V 1).toNat; omega
      | false =>
        have hh : ¬ (r.val e.V 1).getLsbD 0 = true := fun h => by have := hrIff.mp h; rw [hrC'] at this; cases this
        have hlt := (r.val e.V 1).isLt
        simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq] at hh
        change 0 = (r.val e.V 1).toNat; omega
    · have hnot : l ∉ l0 :: rest := fun hm => hcond ((hal_mem l).mp hm)
      simp only [hcond, hnot, ↓reduceIte]; exact ⟨trivial, trivial⟩

private theorem symCollSubgroup_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hpowW : ∃ m, W = 2 ^ m) (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {outs outs' : Array SV} (hoSz : outs.size = SIMD) {ss ss' : SS}
    (h : (symCollSubgroup c act g W outs).run ss = .ok (outs', ss')) :
    SLe ss ss' ∧ outs'.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∀ outsC : Array Out, outsC.size = SIMD →
      ∃ outsC' : Array Out, collSubgroupC c actC g W outsC = .ok outsC' ∧
        outsC'.size = SIMD ∧
        ∀ l < SIMD,
          if g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true then
            (c.kind = .sync ∧ outs'[l]! = outs[l]! ∧ outsC'[l]! = outsC[l]!) ∨
            (outsC'[l]!.inactive = false ∧ outsC'[l]!.approx = false ∧ SVOK e.V outs'[l]! outsC'[l]!.val)
          else outs'[l]! = outs[l]! ∧ outsC'[l]! = outsC[l]! := by
  have hW0 : 0 < W := by obtain ⟨m, hm⟩ := hpowW; rw [hm]; exact Nat.two_pow_pos m
  unfold symCollSubgroup at h
  dsimp only at h
  let onS (l : Nat) : Bool := (act[l]?.getD none).isSome
  let alanes := (List.range' g W).filter onS
  have hon_iff : ∀ (l : Nat), l < SIMD → (onS l = true ↔ (act[l]!).isSome = true) := by
    intro l hl
    simp only [onS, Array.getElem?_eq_getElem (by omega : l < act.size), Option.getD_some,
      getElem!_pos act l (by omega)]
  have hal_mem : ∀ l, l ∈ alanes ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true := by
    intro l
    simp only [alanes, List.mem_filter, mem_range'_iff, and_assoc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hon_iff l (by omega)).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hon_iff l (by omega)).mpr h3⟩
  have hal_lt : ∀ l ∈ alanes, l < SIMD := fun l hl => by
    have := (hal_mem l).mp hl; omega
  have hal_eq_on : ∀ (e : SEnv) (actC : Array (Option (Array Val))), ActOK e.V act actC →
      (List.range' g W).filter (cOn actC) = alanes := by
    intro e actC ha
    apply List.filter_congr
    intro l _; unfold cOn; exact (actOK_on ha l).symm
  cases hal : (List.range' g W).filter (fun l => (act[l]?.getD none).isSome) with
  | nil =>
    rw [hal] at h; dsimp only at h
    change alanes = [] at hal
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    refine ⟨SLe.refl _, hoSz, fun e _ actC ha outsC hoCSz => ?_⟩
    refine ⟨outsC, ?_, hoCSz, fun l hl => ?_⟩
    · unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal]; rfl
    · have hnot : ¬ (g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true) := by
        intro hc; have := (hal_mem l).mpr hc; rw [hal] at this; cases this
      simp [hnot]
  | cons l0 rest =>
    rw [hal] at h; dsimp only at h
    change alanes = l0 :: rest at hal
    have hal_mem' : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true := fun l => by
      rw [← hal]; exact hal_mem l
    cases hck : c.kind with
    | sync =>
      rw [hck] at h; dsimp only at h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      refine ⟨SLe.refl _, hoSz, fun e _ actC ha outsC hoCSz => ?_⟩
      refine ⟨outsC, ?_, hoCSz, fun l hl => ?_⟩
      · unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; rfl
      · split
        · exact .inl ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
    | mma rk =>
      rw [hck] at h; exact (sm_unsup_ok h).elim
    | reduce op s =>
      rw [hck] at h; dsimp only at h
      rw [← hck]
      exact symCollSubgroup_redScan_ok hpowW hgW hal_mem' hoSz h (fun e actC outsC ha => by
        unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; dsimp only; rw [bind_assoc])
    | scan op s incl =>
      rw [hck] at h; dsimp only at h
      rw [← hck]
      exact symCollSubgroup_redScan_ok hpowW hgW hal_mem' hoSz h (fun e actC outsC ha => by
        unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; dsimp only; rw [bind_assoc])
    | any =>
      rw [hck] at h; dsimp only at h
      rw [← hck]
      exact symCollSubgroup_anyAll_ok hgW hal_mem' (.inl hck) hoSz (by rw [hck]; exact h) (fun e actC outsC ha => by
        unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck])
    | all =>
      rw [hck] at h; dsimp only at h
      rw [← hck]
      exact symCollSubgroup_anyAll_ok hgW hal_mem' (.inr hck) hoSz (by rw [hck]; exact h) (fun e actC outsC ha => by
        unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck])
    | activeMask w =>
      rw [hck] at h; dsimp only at h
      cases hokw : okW w with
      | false =>
        simp only [hokw, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
      | true =>
        simp only [hokw, ↓reduceIte] at h
        have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
        obtain ⟨_, hw64⟩ := hokw'
        obtain ⟨bits, s1, h1, h2⟩ := sm_bind_ok h
        obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
        have h1' : ((l0 :: rest).foldlM (m := SM) (fun acc l =>
            bin .or w acc (.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))) (Arg.imm 0)).run ss = .ok (bits, ss') := by
          simpa only [beq_self_eq_true, ↓reduceIte] using h1
        obtain ⟨le1, hres⟩ := symCollSubgroup_activeMask_loop_ok hW32 hw64
          (fun l hl => by have := (hal_mem' l).mp hl; exact ⟨this.1, this.2.1⟩) h1'
        refine ⟨le1, by rw [foldl_set!_size, hoSz], fun e hge actC ha outsC hoCSz => ?_⟩
        obtain ⟨bC, hbC, hbEq⟩ := hres e hge actC ha
        refine ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := .int w (bC &&& mask w) }) outsC, ?_,
          by rw [foldl_set!_size, hoCSz], fun l hl => ?_⟩
        · unfold collSubgroupC; dsimp only
          rw [hal_eq_on e actC ha, hal, hck]; dsimp only
          rw [hbC]; rfl
        · rw [foldl_set!_get! _ _ outs (fun x hx => by rw [hoSz]; exact hal_lt x (hal ▸ hx)) l (by omega),
            foldl_set!_get! _ _ outsC (fun x hx => by rw [hoCSz]; exact hal_lt x (hal ▸ hx)) l (by omega)]
          by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
          · have hmem : l ∈ l0 :: rest := (hal_mem' l).mpr hcond
            simp only [hcond, hmem, ↓reduceIte]
            exact .inr ⟨trivial, trivial, congrArg (Val.int w) hbEq.symm⟩
          · have hnot : l ∉ l0 :: rest := fun hm => hcond ((hal_mem' l).mp hm)
            simp only [hcond, hnot, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ballot w =>
      rw [hck] at h; dsimp only at h
      cases hokw : okW w with
      | false =>
        simp only [hokw, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
      | true =>
        simp only [hokw, ↓reduceIte] at h
        have hokw' := hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
        obtain ⟨_, hw64⟩ := hokw'
        obtain ⟨bits, s1, h1, h2⟩ := sm_bind_ok h
        obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
        have hba_ne : (CollKind.ballot w == CollKind.activeMask w) = false := rfl
        have h1' : ((l0 :: rest).foldlM (m := SM) (fun acc l => do
            let .int aw x ← symArg act l 0 | unsup "SIMD ballot operand"
            unless okW aw do unsup "SIMD ballot operand width"
            let b ← not1 (← eqN aw x (.imm 0))
            let withBit ← bin .or w acc (.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))
            ite w b withBit acc) (Arg.imm 0)).run ss = .ok (bits, ss') := by
          have hfun : (fun acc l => do
              let .int aw x ← symArg act l 0 | unsup "SIMD ballot operand"
              unless okW aw do unsup "SIMD ballot operand width"
              let b ← not1 (← eqN aw x (.imm 0))
              let withBit ← bin .or w acc (.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))
              ite w b withBit acc) =
            (fun acc l =>
              if (CollKind.ballot w == CollKind.activeMask w) = true then
                bin Op.or w acc (Arg.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))
              else do
                let .int aw x ← symArg act l 0 | unsup "SIMD ballot operand"
                unless okW aw do unsup "SIMD ballot operand width"
                let b ← not1 (← eqN aw x (.imm 0))
                let withBit ← bin .or w acc (.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))
                ite w b withBit acc) := by
            funext acc l; simp only [hba_ne, Bool.false_eq_true, ↓reduceIte]
          rw [hfun]; exact h1
        obtain ⟨le1, hres⟩ := symCollSubgroup_ballot_loop_ok hW32 hw64
          (fun l hl => by have := (hal_mem' l).mp hl; exact ⟨this.1, this.2.1⟩) h1'
        refine ⟨le1, by rw [foldl_set!_size, hoSz], fun e hge actC ha outsC hoCSz => ?_⟩
        obtain ⟨bC, hbC, hbEq⟩ := hres e hge actC ha
        refine ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := .int w (bC &&& mask w) }) outsC, ?_,
          by rw [foldl_set!_size, hoCSz], fun l hl => ?_⟩
        · unfold collSubgroupC; dsimp only
          rw [hal_eq_on e actC ha, hal, hck]; dsimp only
          rw [hbC]; rfl
        · rw [foldl_set!_get! _ _ outs (fun x hx => by rw [hoSz]; exact hal_lt x (hal ▸ hx)) l (by omega),
            foldl_set!_get! _ _ outsC (fun x hx => by rw [hoCSz]; exact hal_lt x (hal ▸ hx)) l (by omega)]
          by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
          · have hmem : l ∈ l0 :: rest := (hal_mem' l).mpr hcond
            simp only [hcond, hmem, ↓reduceIte]
            exact .inr ⟨trivial, trivial, congrArg (Val.int w) hbEq.symm⟩
          · have hnot : l ∉ l0 :: rest := fun hm => hcond ((hal_mem' l).mp hm)
            simp only [hcond, hnot, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | isFirst =>
      rw [hck] at h; dsimp only at h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      refine ⟨SLe.refl _, by rw [foldl_set!_size, hoSz], fun e _ actC ha outsC hoCSz => ?_⟩
      refine ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := .int 1 (if l == l0 then 1 else 0) }) outsC, ?_,
        by rw [foldl_set!_size, hoCSz], fun l hl => ?_⟩
      · unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; rfl
      · rw [foldl_set!_get! _ _ outs (fun x hx => by rw [hoSz]; exact hal_lt x (hal ▸ hx)) l (by omega),
          foldl_set!_get! _ _ outsC (fun x hx => by rw [hoCSz]; exact hal_lt x (hal ▸ hx)) l (by omega)]
        by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
        · have hmem : l ∈ l0 :: rest := (hal_mem' l).mpr hcond
          simp only [hcond, hmem, ↓reduceIte]
          refine .inr ⟨trivial, trivial, ?_⟩
          cases (l == l0) <;> rfl
        · have hnot : l ∉ l0 :: rest := fun hm => hcond ((hal_mem' l).mp hm)
          simp only [hcond, hnot, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | broadcastFirst =>
      rw [hck] at h; dsimp only at h
      obtain ⟨v, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      have hs1 := arg_pure_state h1; subst hs1
      refine ⟨SLe.refl _, by rw [foldl_set!_size, hoSz], fun e _ actC ha outsC hoCSz => ?_⟩
      obtain ⟨-, -, -, vc, hvc, hokv⟩ := sm_arg_ok ha h1
      refine ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := vc }) outsC, ?_,
        by rw [foldl_set!_size, hoCSz], fun l hl => ?_⟩
      · unfold collSubgroupC; dsimp only
        rw [hal_eq_on e actC ha, hal, hck]; dsimp only
        rw [hvc]; rfl
      · rw [foldl_set!_get! _ _ outs (fun x hx => by rw [hoSz]; exact hal_lt x (hal ▸ hx)) l (by omega),
          foldl_set!_get! _ _ outsC (fun x hx => by rw [hoCSz]; exact hal_lt x (hal ▸ hx)) l (by omega)]
        by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
        · have hmem : l ∈ l0 :: rest := (hal_mem' l).mpr hcond
          simp only [hcond, hmem, ↓reduceIte]
          exact .inr ⟨trivial, trivial, hokv⟩
        · have hnot : l ∉ l0 :: rest := fun hm => hcond ((hal_mem' l).mp hm)
          simp only [hcond, hnot, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | shuffle | broadcast | shuffleXor | shuffleDown | shuffleUp | rotateDown | rotateUp
      | fillUp _ | fillDown _ =>
      rw [← hck]
      exact symCollSubgroup_shuf_ok hactSz hW0 hW32 hgW hal_mem' (by rw [hck]) hoSz
        (by rw [hck] at h; exact h)
        (fun e actC outsC ha => by unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck])

/-! ## `simdgroup_matrix_8x8_multiply_accumulate` (`symMmaAll`) -/

private theorem nat_fold_eq_foldl {α : Type} (n : Nat) (f : Nat → α → α) (x0 : α) :
    Nat.fold n (fun k _ acc => f k acc) x0 = (List.range n).foldl (fun acc k => f k acc) x0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.fold_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private theorem fragAt_lt_63 : ∀ l < SIMD, fragAt l + 1 < 64 := by
  intro l hl
  unfold fragAt fragCoords
  dsimp only
  have h1 : (l / 4 &&& 4) ≤ 4 := Nat.and_le_right
  have h2 : (l / 2) % 4 ≤ 3 := by omega
  have h3 : (l / 4 &&& 2) ≤ 2 := Nat.and_le_right
  have h4 : l % 2 ≤ 1 := by omega
  omega

private theorem svsOK_replicate_unset (V : Nat → PBV) :
    ∀ (k : Nat) (vs : List Val), vs.length = k → SVsOK V (List.replicate k SV.unset) vs
  | 0, [], _ => trivial
  | k + 1, _ :: vs, h => ⟨trivial, svsOK_replicate_unset V k vs (by simp at h; omega)⟩
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h

private theorem fkind_bits_le64 (k : FKind) : k.bits ≤ 64 := by cases k <;> decide

private theorem symMmaFma_ok {ak : FKind} (hak : ak = .float ∨ ak = .half) (ftz : Bool)
    {a b c r : Arg} {ss ss' : SS} (h : (symMmaFma ak ftz a b c).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' →
      let fz := ftz && ak == .float
      Int.u64 (r.val e.V ak.bits) =
        if ak == .float then fmaF32 fz (Int.u64 (a.val e.V ak.bits)) (Int.u64 (b.val e.V ak.bits)) (Int.u64 (c.val e.V ak.bits))
        else (Float.fma ak fz (Int.u64 (a.val e.V ak.bits)) (Int.u64 (b.val e.V ak.bits)) (Int.u64 (c.val e.V ak.bits))).bits := by
  unfold symMmaFma at h
  rcases hak with rfl | rfl
  · simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte] at h ⊢
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have h32 : (32 : Nat) ≤ 64 := by omega
    have heq := u64_opq_eq (o := .mmaFma32 ftz) h32 h32 h32 h32 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat h32] at heq
    exact heq
  · simp only [show (FKind.half == .float) = false from rfl, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at h ⊢
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have h16 : FKind.bits .half ≤ 64 := by decide
    have heq := u64_opq_eq (o := .fma .half ftz) h16 h16 h16 h16 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat h16] at heq
    exact heq

private theorem symMmaElem_ok {rk ak : FKind} (hak : ak = .float ∨ ak = .half)
    {sv : SV} {r : Arg} {ss ss' : SS} (h : (symMmaElem rk ak sv).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' → ∀ vc, SVOK e.V sv vc →
      ∃ k x, vc = .flt k x ∧
        (if k == ak then (pure x : R UInt64)
         else if ak == .float && (k == .half || k == .bfloat) then
           pure (Float.cvtR k .float (Float.roundE .float) x)
         else throw (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}")) =
          .ok (Int.u64 (r.val e.V ak.bits)) := by
  unfold symMmaElem at h
  cases sv with
  | flt k a =>
    dsimp only at h
    by_cases hka : (k == ak) = true
    · simp only [hka, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      have hk_eq : k = ak := beq_iff_eq.mp hka
      refine ⟨SLe.refl _, fun e _ vc hvc => ?_⟩
      simp only [SVOK] at hvc
      subst hk_eq
      exact ⟨k, Int.u64 (r.val e.V k.bits), hvc, by simp [pure, Except.pure]⟩
    · simp only [hka, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hpr : (ak == .float && (k == .half || k == .bfloat)) = true
      · simp only [hpr, ↓reduceIte] at h
        obtain ⟨hf, hob⟩ := sm_liftD_ok h
        obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
        have ha_eq : ak = .float := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hpr).1
        subst ha_eq
        have hk64 := fkind_bits_le64 k
        have h32 : (32 : Nat) ≤ 64 := by omega
        refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg vc hvc => ?_⟩
        simp only [SVOK] at hvc
        have heq := u64_opq_eq (o := .mmaCvtF32 k) h32 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
        simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
        refine ⟨k, Int.u64 (a.val e.V k.bits), hvc, ?_⟩
        simp only [hka, Bool.false_eq_true, ↓reduceIte, hpr, pure, Except.pure, FKind.bits, heq]
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at h
        exact (sm_unsup_ok h).elim
  | _ => exact (sm_unsup_ok h).elim

private theorem actOK_any_isNone {V : Nat → PBV} {act : Array (Option (Array SV))}
    {actC : Array (Option (Array Val))} (ha : ActOK V act actC)
    (hnone : act.any Option.isNone = false) :
    actC.any Option.isNone = false := by
  obtain ⟨hsz1, hsz2, hlanes⟩ := ha
  rw [Array.any_eq_false] at hnone ⊢
  intro i hi
  have hi' : i < SIMD := by omega
  have h1 := hnone i (by omega)
  have hl := hlanes i hi'
  rw [getElem!_pos act i (by omega), getElem!_pos actC i hi] at hl
  cases hact : act[i]'(by omega) with
  | none => simp [hact] at h1
  | some as =>
    cases hactC : actC[i] with
    | none => simp [hact, hactC] at hl
    | some ac => simp

private theorem forIn_except_list {α β : Type} (l : List α) (init : β)
    (f : β → α → R β) :
    forIn (m := R) l init (fun x acc => do return ForInStep.yield (← f acc x)) =
      l.foldlM f init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldlM_cons, bind, Except.bind]
    cases f init x with
    | error e => rfl
    | ok b => exact ih b

private theorem forIn_list_congr {α β : Type} (l : List α) (init : β) (f g : α → β → R (ForInStep β))
    (h : ∀ x s, f x s = g x s) :
    forIn (m := R) l init f = forIn (m := R) l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, h x init, bind, Except.bind]
    cases g x init with
    | error _ => rfl
    | ok r => cases r with | done b => rfl | yield b => exact ih b

private theorem mmaAll_eq_foldlM (rk : FKind) (ftz : Bool) (actC : Array (Option (Array Val)))
    (hnone : actC.any Option.isNone = false) :
    let ak : FKind := if rk == .half then .half else .float
    let fz := ftz && ak == .float
    let initM : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
    mmaAll rk ftz actC = (do
      let (m, poison, undef, n) ← (List.range SIMD).foldlM (fun (m, poison, undef, n) l => do
        let p0 := fragAt l
        ([0, 1, 2] : List Nat).foldlM (fun (m, poison, undef, n) i => do
          let .vec es ← mmaOpndC actC l i | throw (.unsupported "simdgroup_matrix operand")
          let n := if i == 2 then es.size else n
          let (m, poison, undef) ← ([0, 1] : List Nat).foldlM (fun (m, poison, undef) e =>
            mmaStepE rk ak p0 i m poison undef es e) (m, poison, undef)
          pure (m, poison, undef, n)) (m, poison, undef, n)) (initM, false, false, 2)
      let d := mma8 ak fz m[0]! m[1]! m[2]!
      let fin := fun (x : UInt64) =>
        if poison then Val.poison (.float rk)
        else if rk == .bfloat then Val.flt rk (Float.cvtR .float .bfloat Float.roundBf x)
        else Val.flt rk x
      let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
      pure ((Array.range SIMD).map fun l =>
        let p0 := fragAt l
        ({ val := .vec ((tail.set! 0 (fin d[p0]!)).set! 1 (fin d[p0 + 1]!)), approx := undef } : Out))) := by
  intro ak fz initM
  unfold mmaAll
  simp only [hnone, Bool.false_eq_true, ↓reduceIte]
  have hrS : List.range' 0 SIMD 1 = List.range SIMD := by decide
  have hr3 : List.range' 0 3 1 = [0, 1, 2] := rfl
  have hr2 : List.range' 0 2 1 = [0, 1] := rfl
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, hrS, hr3, hr2]
  congr 1
  rw [← forIn_except_list]
  apply forIn_list_congr
  intro l st
  congr 1
  rw [← forIn_except_list]
  apply forIn_list_congr
  intro i ⟨m, poison, undef, n⟩
  have hbind_ok : ∀ {α β : Type} (a : α) (f : α → R β), Except.bind (Except.ok a) f = f a := fun _ _ => rfl
  have hbind_err : ∀ {α β : Type} (e : Fault) (f : α → R β), Except.bind (Except.error e) f = Except.error e := fun _ _ => rfl
  have hbind_assoc : ∀ {α β γ : Type} (x : R α) (f : α → R β) (g : β → R γ),
      Except.bind (Except.bind x f) g = Except.bind x (fun a => Except.bind (f a) g) := by
    intro _ _ _ x _ _; cases x <;> rfl
  simp only [bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hbind_assoc, hbind_ok, hbind_err]
  dsimp only [mmaOpndC]
  cases actC[l]? with
  | none => rfl
  | some oa =>
    cases oa with
    | none => rfl
    | some a =>
      dsimp only
      cases a[i]? with
      | none => rfl
      | some v =>
        simp only [pure, Except.pure, hbind_ok]
        cases v with
        | vec es =>
          simp only [hbind_assoc, hbind_ok]
          have hstep_inner :
              (forIn (m := R) ([0, 1] : List Nat) (m, poison, undef) fun e x =>
                match es[e]? with
                | some (Val.flt k x_1) =>
                  if (k == ak) = true then
                    Except.ok (ForInStep.yield (x.1.modify i (·.set! (fragAt l + e) x_1), x.2.1, x.2.2))
                  else if (ak == .float && (k == .half || k == .bfloat)) = true then
                    Except.ok (ForInStep.yield (x.1.modify i (·.set! (fragAt l + e)
                      (Float.cvtR k .float (Float.roundE .float) x_1)), x.2.1, x.2.2))
                  else Except.error (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}")
                | some (Val.poison _) => Except.ok (ForInStep.yield (x.1.modify i (·.set! (fragAt l + e) 0), true, x.2.2))
                | some (Val.undef _) => Except.ok (ForInStep.yield (x.1.modify i (·.set! (fragAt l + e) 0), x.2.1, true))
                | _ => Except.error (.unsupported "simdgroup_matrix operand element")) =
              (([0, 1] : List Nat).foldlM (fun x e => mmaStepE rk ak (fragAt l) i x.1 x.2.1 x.2.2 es e)
                (m, poison, undef)) := by
            rw [← forIn_except_list]
            apply forIn_list_congr
            intro e ⟨m1, p1, u1⟩
            dsimp only [mmaStepE]
            cases es[e]? with
            | none => rfl
            | some v =>
              cases v with
              | flt k x =>
                dsimp only
                by_cases hka : (k == ak) = true
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hka), ite_eq_left_of_eq_true _ _ (eq_true hka)]; rfl
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hka), ite_eq_right_of_eq_false _ _ (eq_false hka)]
                  by_cases hkb : (ak == .float && (k == .half || k == .bfloat)) = true
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hkb), ite_eq_left_of_eq_true _ _ (eq_true hkb)]; rfl
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hkb), ite_eq_right_of_eq_false _ _ (eq_false hkb)]; rfl
              | poison _ => rfl
              | undef _ => rfl
              | _ => rfl
          by_cases hi2 : (i == 2) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hi2), ite_eq_left_of_eq_true _ _ (eq_true hi2)]
            exact congrArg (fun x => Except.bind x (fun a => Except.ok (ForInStep.yield (a.1, a.2.1, a.2.2, es.size)))) hstep_inner
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hi2), ite_eq_right_of_eq_false _ _ (eq_false hi2)]
            exact congrArg (fun x => Except.bind x (fun a => Except.ok (ForInStep.yield (a.1, a.2.1, a.2.2, n)))) hstep_inner
        | _ => rfl

private theorem mmaModSz (arr : Array (Array Arg)) (idx p : Nat) (x : Arg)
    (hA : arr.size = 3) (hA64 : ∀ k < 3, arr[k]!.size = 64) :
    (arr.modify idx (·.set! p x)).size = 3 ∧
    ∀ k < 3, (arr.modify idx (·.set! p x))[k]!.size = 64 := by
  refine ⟨by simp [hA], fun k hk => ?_⟩
  rw [getElem!_pos _ k (by simp [hA]; omega), Array.getElem_modify]
  split
  · simpa [Array.size_set!, getElem!_pos arr k (by omega)] using hA64 k hk
  · simpa [getElem!_pos arr k (by omega)] using hA64 k hk

private theorem mmaMOK_modify {ak : FKind} {V : Nat → PBV} {mS : Array (Array Arg)}
    {mC : Array (Array UInt64)} {i p : Nat} (xp : Arg) (_hp : p < 64)
    (hM : MmaMOK ak V mS mC) :
    MmaMOK ak V (mS.modify i (·.set! p xp))
      (mC.modify i (·.set! p (Int.u64 (xp.val V ak.bits)))) := by
  obtain ⟨hMS, hMC, hMe⟩ := hM
  refine ⟨by simp [hMS], by simp [hMC], fun k hk => ?_⟩
  rw [getElem!_pos _ k (by simp [hMS]; omega), Array.getElem_modify,
    getElem!_pos _ k (by simp [hMC]; omega), Array.getElem_modify]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    obtain ⟨h64S, h64C, hval⟩ := hMe i hk
    refine ⟨by simpa [Array.size_set!, getElem!_pos mS i (by omega)] using h64S,
      by simpa [Array.size_set!, getElem!_pos mC i (by omega)] using h64C,
      fun q hq => ?_⟩
    have hqS : q < (mS[i]'(by omega)).size := by
      rw [getElem!_pos mS i (by omega)] at h64S; omega
    have hqC : q < (mC[i]'(by omega)).size := by
      rw [getElem!_pos mC i (by omega)] at h64C; omega
    rw [getElem!_pos _ q (by simp [hqS]), getElem!_pos _ q (by simp [hqC])]
    simp only [Array.set!]
    rw [Array.getElem_setIfInBounds hqS, Array.getElem_setIfInBounds hqC]
    split
    · rfl
    · simpa [getElem!_pos mS i (by omega), getElem!_pos mC i (by omega),
        getElem!_pos (mS[i]'(by omega)) q hqS,
        getElem!_pos (mC[i]'(by omega)) q hqC] using hval q hq
  · simp only [hik, ↓reduceIte]
    simpa [getElem!_pos mS k (by omega), getElem!_pos mC k (by omega)] using hMe k hk

private theorem mmaStepE_ok {rk ak : FKind} {p0 i ei : Nat} {mC : Array (Array UInt64)}
    {esC : Array Val} {k : FKind} {xc out : UInt64}
    (hei : ei < esC.size) (hes : esC[ei] = .flt k xc)
    (hr : (if k == ak then pure xc
      else if ak == .float && (k == .half || k == .bfloat) then
        pure (Float.cvtR k .float (Float.roundE .float) xc)
      else throw (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}") : R UInt64) = .ok out) :
    mmaStepE rk ak p0 i mC false false esC ei = .ok (mC.modify i (·.set! (p0 + ei) out), false, false) := by
  unfold mmaStepE
  rw [Array.getElem?_eq_getElem hei, hes]; dsimp only
  by_cases hka : (k == ak) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hka)] at hr ⊢
    have hEq : xc = out := Except.ok.inj hr
    rw [hEq]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hka)] at hr ⊢
    by_cases hkb : (ak == .float && (k == .half || k == .bfloat)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkb)] at hr ⊢
      have hEq : Float.cvtR k .float (Float.roundE .float) xc = out := Except.ok.inj hr
      rw [hEq]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkb)] at hr; cases hr

private theorem symMmaGatherLane_ok {rk ak : FKind} (hak : ak = .float ∨ ak = .half)
    {act : Array (Option (Array SV))} (hactSz : act.size = SIMD)
    {l : Nat} (hl_lt : l < SIMD)
    {st st1 : Array (Array Arg) × Nat} {s s1 : SS}
    (hmSz : st.1.size = 3) (hm64 : ∀ i < 3, st.1[i]!.size = 64)
    (hst : (([0, 1, 2] : List Nat).foldlM (m := SM) (fun (m, n) i => do
      let v ← match act[l]? with
        | some (some a) => match a[i]? with
          | some v => pure v
          | none => unsup "simdgroup_matrix multiply_accumulate operands"
        | _ => unsup "operand of an inactive lane"
      let .vec es := v | unsup "simdgroup_matrix operand"
      let n := if i == 2 then es.length else n
      let m ← ([0, 1] : List Nat).foldlM (m := SM) (fun m e => do
        match es[e]? with
        | some sv =>
          let x ← symMmaElem rk ak sv
          pure (m.modify i (·.set! (fragAt l + e) x))
        | none => unsup "simdgroup_matrix operand element") m
      pure (m, n)) st).run s = .ok (st1, s1)) :
    SLe s s1 ∧ st1.1.size = 3 ∧ (∀ i < 3, st1.1[i]!.size = 64) ∧
    ∀ e, Good e s1 → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∀ mC0, MmaMOK ak e.V st.1 mC0 →
      ∃ mC1, (([0, 1, 2] : List Nat).foldlM (fun (mC, poison, undef, nC) i => do
        let .vec es ← mmaOpndC actC l i | throw (Fault.unsupported "simdgroup_matrix operand")
        let nC := if i == 2 then es.size else nC
        let (mC, poison, undef) ← ([0, 1] : List Nat).foldlM (fun (mC, poison, undef) ei =>
          mmaStepE rk ak (fragAt l) i mC poison undef es ei) (mC, poison, undef)
        pure (mC, poison, undef, nC)) (mC0, false, false, st.2)) =
          .ok (mC1, false, false, st1.2) ∧
        MmaMOK ak e.V st1.1 mC1 := by
  have hp0 : fragAt l + 1 < 64 := fragAt_lt_63 l hl_lt
  have hinner := sm_foldlM_ok ([0, 1, 2] : List Nat)
    (fun doneI stI sI =>
      stI.1.size = 3 ∧ (∀ i < 3, stI.1[i]!.size = 64) ∧
      ∀ e, Good e sI → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        ∀ mC0, MmaMOK ak e.V st.1 mC0 →
        ∃ mC1, (doneI.foldlM (fun (mC, poison, undef, nC) i => do
          let .vec es ← mmaOpndC actC l i | throw (Fault.unsupported "simdgroup_matrix operand")
          let nC := if i == 2 then es.size else nC
          let (mC, poison, undef) ← ([0, 1] : List Nat).foldlM (fun (mC, poison, undef) ei =>
            mmaStepE rk ak (fragAt l) i mC poison undef es ei) (mC, poison, undef)
          pure (mC, poison, undef, nC)) (mC0, false, false, st.2)) =
            .ok (mC1, false, false, stI.2) ∧
          MmaMOK ak e.V stI.1 mC1)
    (fun doneI i restI stI sI stI1 sI1 hdoneI hinvI hstI => by
      obtain ⟨hISz, hI64, hprevI⟩ := hinvI
      cases hv_eq : act[l]? with
      | none => rw [hv_eq] at hstI; exact (sm_unsup_ok (sm_bind_ok hstI).choose_spec.choose_spec.1).elim
      | some oa =>
        cases oa with
        | none => rw [hv_eq] at hstI; exact (sm_unsup_ok (sm_bind_ok hstI).choose_spec.choose_spec.1).elim
        | some a =>
          rw [hv_eq] at hstI; dsimp only at hstI
          cases hai : a[i]? with
          | none => rw [hai] at hstI; exact (sm_unsup_ok (sm_bind_ok hstI).choose_spec.choose_spec.1).elim
          | some v0 =>
            rw [hai] at hstI; dsimp only at hstI
            obtain ⟨v, sIa, hv, hstI1⟩ := sm_bind_ok hstI
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hv
            cases v with
            | vec es =>
              dsimp only at hstI1
              obtain ⟨mI1, sIb, hmE, hpE⟩ := sm_bind_ok hstI1
              obtain ⟨rfl, rfl⟩ := sm_pure_ok hpE
              simp only [List.foldlM_cons, List.foldlM_nil] at hmE
              cases he0 : es[0]? with
              | none => rw [he0] at hmE; exact (sm_unsup_ok (sm_bind_ok hmE).choose_spec.choose_spec.1).elim
              | some sv0 =>
                rw [he0] at hmE
                obtain ⟨mE0, sE0, hE0, hE1⟩ := sm_bind_ok hmE
                obtain ⟨x0, sE0', hx0, hp0'⟩ := sm_bind_ok hE0
                obtain ⟨rfl, rfl⟩ := sm_pure_ok hp0'
                cases he1 : es[1]? with
                | none => rw [he1] at hE1; exact (sm_unsup_ok (sm_bind_ok hE1).choose_spec.choose_spec.1).elim
                | some sv1 =>
                  rw [he1] at hE1
                  obtain ⟨mE1, sE1, hE1a, hE1b⟩ := sm_bind_ok hE1
                  obtain ⟨rfl, rfl⟩ := sm_pure_ok hE1b
                  obtain ⟨x1, sE1', hx1, hp1'⟩ := sm_bind_ok hE1a
                  obtain ⟨rfl, rfl⟩ := sm_pure_ok hp1'
                  obtain ⟨hle0, vx0⟩ := symMmaElem_ok hak hx0
                  obtain ⟨hle1, vx1⟩ := symMmaElem_ok hak hx1
                  obtain ⟨hSz0, h640⟩ := mmaModSz stI.1 i (fragAt l + 0) x0 hISz hI64
                  obtain ⟨hSz1, h641⟩ := mmaModSz _ i (fragAt l + 1) x1 hSz0 h640
                  refine ⟨hle0.trans hle1, hSz1, h641, fun e hge actC ha mC0 hm0 => ?_⟩
                  obtain ⟨mC_prev, hprevRun, hMprev⟩ := hprevI e (hge.mono (hle0.trans hle1)) actC ha mC0 hm0
                  have hactCSz : actC.size = SIMD := ha.2.1
                  have hlOK := ha.2.2 l hl_lt
                  rw [getElem!_pos act l (by omega), getElem!_pos actC l (by omega)] at hlOK
                  have ha_at : act[l]'(by omega) = some a := by
                    simpa [Array.getElem?_eq_getElem (by omega : l < act.size)] using hv_eq
                  cases hac_at : actC[l]'(by omega) with
                  | none => simp [ha_at, hac_at] at hlOK
                  | some aC =>
                    simp only [ha_at, hac_at] at hlOK
                    have hi_a : i < a.size := by
                      cases Nat.lt_or_ge i a.size with
                      | inl h => exact h
                      | inr h => simp [Array.getElem?_eq_none h] at hai
                    have haSzEq : a.size = aC.size := by simpa using SVsOK.length hlOK
                    have hi_aC : i < aC.size := by omega
                    have hsv_i : SVOK e.V (.vec es) aC[i] := by
                      have h1 := SVsOK.getElem hlOK i (by simpa using hi_a) (by simpa using hi_aC)
                      have hv0_eq : a[i] = .vec es := by simpa [Array.getElem?_eq_getElem hi_a] using hai
                      simpa [hv0_eq] using h1
                    cases hvecC : aC[i] with
                    | vec esC =>
                      rw [hvecC] at hsv_i
                      simp only [SVOK] at hsv_i
                      have hesLen : es.length = esC.size := by simpa using SVsOK.length hsv_i
                      have h0es : 0 < es.length := by
                        cases Nat.lt_or_ge 0 es.length with
                        | inl h => exact h
                        | inr h => simp [List.getElem?_eq_none h] at he0
                      have h1es : 1 < es.length := by
                        cases Nat.lt_or_ge 1 es.length with
                        | inl h => exact h
                        | inr h => simp [List.getElem?_eq_none h] at he1
                      have hsv0 : SVOK e.V sv0 esC[0] := by
                        have h1 := SVsOK.getElem hsv_i 0 h0es (by simpa [hesLen] using h0es)
                        have he0' : es[0] = sv0 := by simpa [List.getElem?_eq_getElem h0es] using he0
                        simpa [he0'] using h1
                      have hsv1 : SVOK e.V sv1 esC[1] := by
                        have h1 := SVsOK.getElem hsv_i 1 h1es (by simpa [hesLen] using h1es)
                        have he1' : es[1] = sv1 := by simpa [List.getElem?_eq_getElem h1es] using he1
                        simpa [he1'] using h1
                      obtain ⟨k0, xc0, hxc0, hr0⟩ := vx0 e (hge.mono hle1) esC[0] hsv0
                      obtain ⟨k1, xc1, hxc1, hr1⟩ := vx1 e hge esC[1] hsv1
                      let mC1 := (mC_prev.modify i (·.set! (fragAt l + 0) (Int.u64 (x0.val e.V ak.bits)))).modify i
                        (·.set! (fragAt l + 1) (Int.u64 (x1.val e.V ak.bits)))
                      refine ⟨mC1, ?_, mmaMOK_modify x1 hp0 (mmaMOK_modify x0 (by omega) hMprev)⟩
                      have hopnd : mmaOpndC actC l i = .ok (.vec esC) := by
                        unfold mmaOpndC
                        rw [Array.getElem?_eq_getElem (by omega), hac_at]; dsimp only
                        rw [Array.getElem?_eq_getElem hi_aC, hvecC]; rfl
                      have hst0 := mmaStepE_ok (rk := rk) (ak := ak) (p0 := fragAt l) (i := i)
                        (mC := mC_prev) (by omega) hxc0 hr0
                      have hst1 := mmaStepE_ok (rk := rk) (ak := ak) (p0 := fragAt l) (i := i)
                        (mC := mC_prev.modify i (·.set! (fragAt l + 0) (Int.u64 (x0.val e.V ak.bits))))
                        (by omega) hxc1 hr1
                      rw [List.foldlM_append, hprevRun, r_bind_ok, List.foldlM_cons]
                      dsimp only
                      rw [hopnd, r_bind_ok]
                      dsimp only
                      rw [List.foldlM_cons, hst0, r_bind_ok, List.foldlM_cons, hst1, r_bind_ok,
                        List.foldlM_nil, pure_bind, hesLen]; rfl
                    | _ => rw [hvecC] at hsv_i; exact hsv_i.elim
            | _ => exact (sm_unsup_ok hstI1).elim)
    ([0, 1, 2] : List Nat) [] st s st1 s1 rfl
    ⟨hmSz, hm64, fun _ _ _ _ mC0 hm0 => ⟨mC0, rfl, hm0⟩⟩ hst
  simpa only [List.nil_append] using hinner

private theorem symMmaGather_ok {rk ak : FKind} (hak : ak = .float ∨ ak = .half)
    {act : Array (Option (Array SV))} (hactSz : act.size = SIMD)
    {m : Array (Array Arg)} {n : Nat} {ss s1 : SS}
    (hm : ((List.range SIMD).foldlM (m := SM) (fun (m, n) l => do
      let p0 := fragAt l
      ([0, 1, 2] : List Nat).foldlM (m := SM) (fun (m, n) i => do
        let v ← match act[l]? with
          | some (some a) => match a[i]? with
            | some v => pure v
            | none => unsup "simdgroup_matrix multiply_accumulate operands"
          | _ => unsup "operand of an inactive lane"
        let .vec es := v | unsup "simdgroup_matrix operand"
        let n := if i == 2 then es.length else n
        let m ← ([0, 1] : List Nat).foldlM (m := SM) (fun m e => do
          match es[e]? with
          | some sv =>
            let x ← symMmaElem rk ak sv
            pure (m.modify i (·.set! (p0 + e) x))
          | none => unsup "simdgroup_matrix operand element") m
        pure (m, n)) (m, n))
      (#[Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0)], 2)).run ss = .ok ((m, n), s1)) :
    SLe ss s1 ∧ m.size = 3 ∧ (∀ i < 3, m[i]!.size = 64) ∧
    ∀ e, Good e s1 → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      let initMC : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
      ∃ mC, ((List.range SIMD).foldlM (fun (mC, poison, undef, nC) l => do
        let p0 := fragAt l
        ([0, 1, 2] : List Nat).foldlM (fun (mC, poison, undef, nC) i => do
          let .vec es ← mmaOpndC actC l i | throw (Fault.unsupported "simdgroup_matrix operand")
          let nC := if i == 2 then es.size else nC
          let (mC, poison, undef) ← ([0, 1] : List Nat).foldlM (fun (mC, poison, undef) ei =>
            mmaStepE rk ak p0 i mC poison undef es ei) (mC, poison, undef)
          pure (mC, poison, undef, nC)) (mC, poison, undef, nC)) (initMC, false, false, 2)) =
          .ok (mC, false, false, n) ∧
        MmaMOK ak e.V m mC := by
  have hm_ok := sm_foldlM_ok (List.range SIMD)
    (fun done st s =>
      st.1.size = 3 ∧ (∀ i < 3, st.1[i]!.size = 64) ∧
      ∀ e, Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        let initMC : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
        ∃ mC, (done.foldlM (fun (mC, poison, undef, nC) l => do
          let p0 := fragAt l
          ([0, 1, 2] : List Nat).foldlM (fun (mC, poison, undef, nC) i => do
            let .vec es ← mmaOpndC actC l i | throw (Fault.unsupported "simdgroup_matrix operand")
            let nC := if i == 2 then es.size else nC
            let (mC, poison, undef) ← ([0, 1] : List Nat).foldlM (fun (mC, poison, undef) ei =>
              mmaStepE rk ak p0 i mC poison undef es ei) (mC, poison, undef)
            pure (mC, poison, undef, nC)) (mC, poison, undef, nC)) (initMC, false, false, 2)) =
            .ok (mC, false, false, st.2) ∧
          MmaMOK ak e.V st.1 mC)
    (fun done l rest st s st1 s1 hdone hinv hst => by
      have hl_lt : l < SIMD := by
        have hlen := congrArg List.length hdone; simp at hlen
        have hl' := range_elem hdone; omega
      obtain ⟨hmSz, hm64, hprev⟩ := hinv
      obtain ⟨hleI, hSzI, h64I, hsemI⟩ := symMmaGatherLane_ok hak hactSz hl_lt hmSz hm64 hst
      refine ⟨hleI, hSzI, h64I, fun e hge actC ha => ?_⟩
      obtain ⟨mC0, hrun0, hM0⟩ := hprev e (hge.mono hleI) actC ha
      obtain ⟨mC1, hrun1, hM1⟩ := hsemI e hge actC ha mC0 hM0
      refine ⟨mC1, ?_, hM1⟩
      rw [List.foldlM_append, hrun0, r_bind_ok, List.foldlM_cons]
      simp only [List.foldlM_nil, bind_pure]
      exact hrun1)
    (List.range SIMD) [] (#[Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0)], 2)
    ss (m, n) s1 rfl
    ⟨rfl, fun i hi => by match i with | 0 | 1 | 2 => simp | _ + 3 => omega, fun e _ actC _ =>
      ⟨#[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0], rfl,
        rfl, rfl, fun i hi => by
          match i with
          | 0 | 1 | 2 =>
            refine ⟨by simp, by simp, fun p hp => ?_⟩
            show Int.u64 ((Array.replicate 64 (Arg.imm 0))[p]!.val e.V ak.bits) = (Array.replicate 64 (0 : UInt64))[p]!
            rw [getElem!_pos (Array.replicate 64 (Arg.imm 0)) p (by simp; omega),
              getElem!_pos (Array.replicate 64 (0 : UInt64)) p (by simp; omega)]
            simp [Int.u64, Arg.val]
          | _ + 3 => omega⟩⟩
    hm
  simpa only [List.nil_append] using hm_ok

private theorem symMmaFmaLoop_ok {ak : FKind} (hak : ak = .float ∨ ak = .half) (ftz : Bool)
    {m : Array (Array Arg)} {d : List Arg} {s1 s2 : SS}
    (hd : ((List.range 64).mapM fun ij =>
      (List.range 8).foldlM (fun acc k =>
        symMmaFma ak ftz m[0]![ij / 8 * 8 + k]! m[1]![k * 8 + ij % 8]! acc) m[2]![ij]!).run s1 = .ok (d, s2)) :
    let fz := ftz && ak == .float
    SLe s1 s2 ∧ d.length = 64 ∧
    ∀ ij (h1 : ij < d.length) (_ : ij < 64), ∀ e, Good e s2 → ∀ mC, MmaMOK ak e.V m mC →
      Int.u64 (d[ij].val e.V ak.bits) = (mma8 ak fz mC[0]! mC[1]! mC[2]!)[ij]! := by
  intro fz
  have hd_ok := sm_mapM_ok hd
    (fun ij r s => ∀ e, Good e s → ∀ mC, MmaMOK ak e.V m mC →
      Int.u64 (r.val e.V ak.bits) =
        (if ak == .float then Nat.fold 8 (fun k _ acc => fmaF32 fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc) mC[2]![ij]!
         else Nat.fold 8 (fun k _ acc => (Float.fma ak fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc).bits) mC[2]![ij]!))
    (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
    (fun ij hij s0 r s1 _ hr => by
      have hij64 : ij < 64 := List.mem_range.mp hij
      have hfold8 := sm_foldlM_ok (List.range 8)
        (fun done acc s => ∀ e, Good e s → ∀ mC, MmaMOK ak e.V m mC →
          Int.u64 (acc.val e.V ak.bits) =
            done.foldl (fun acc k =>
              if ak == .float then fmaF32 fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc
              else (Float.fma ak fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc).bits) mC[2]![ij]!)
        (fun done k rest acc s acc1 s1 hdone hinv hst => by
          have hk8 : k < 8 := by
            have hlen := congrArg List.length hdone; simp at hlen
            have hk' := range_elem hdone; omega
          obtain ⟨hle, hfma⟩ := symMmaFma_ok hak ftz hst
          refine ⟨hle, fun e hge mC hM => ?_⟩
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hfma e hge, hinv e (hge.mono hle) mC hM]
          have hA := (hM.2.2 0 (by omega)).2.2 (ij / 8 * 8 + k) (by omega)
          have hB := (hM.2.2 1 (by omega)).2.2 (k * 8 + ij % 8) (by omega)
          rw [hA, hB])
        (List.range 8) [] m[2]![ij]! s0 r s1 rfl
        (fun e _ mC hM => (hM.2.2 2 (by omega)).2.2 ij hij64)
        hr
      obtain ⟨hle, hv⟩ := hfold8
      refine ⟨hle, fun e hge mC hM => ?_⟩
      rw [hv e hge mC hM]
      rcases hak with h | h
      · simp only [h, beq_self_eq_true, ↓reduceIte, List.nil_append]
        rw [nat_fold_eq_foldl]
      · simp only [h, show (FKind.half == .float) = false from rfl, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [nat_fold_eq_foldl])
  obtain ⟨hle2, hdLen, hdVal⟩ := hd_ok
  simp only [List.length_range] at hdLen
  refine ⟨hle2, hdLen, fun ij h1 h2 e hge mC hM => ?_⟩
  have hdv := hdVal ij h1 (by simpa using h2) e hge mC hM
  simp only [List.getElem_range] at hdv
  rw [hdv]; symm
  unfold mma8
  rw [getElem!_pos _ ij (by simp; omega), Array.getElem_map, Array.getElem_range]

private theorem symMmaRound_ok {rk : FKind} (hdb : (rk == .double) = false) {ftz : Bool}
    {m : Array (Array Arg)} {d d' : List Arg} {s2 ss' : SS}
    (hdLen : d.length = 64)
    (hdVal : ∀ ij (h1 : ij < d.length) (_ : ij < 64), ∀ e, Good e s2 → ∀ mC,
      MmaMOK (if rk == .half then FKind.half else FKind.float) e.V m mC →
      Int.u64 (d[ij].val e.V (if rk == .half then FKind.half else FKind.float).bits) =
        (mma8 (if rk == .half then FKind.half else FKind.float)
          (ftz && (if rk == .half then FKind.half else FKind.float) == FKind.float) mC[0]! mC[1]! mC[2]!)[ij]!)
    (hd' : (if rk == .bfloat then d.mapM (fun x => opq .mmaCvtBf x) else pure d).run s2 = .ok (d', ss')) :
    let ak := if rk == .half then .half else .float
    let fz := ftz && ak == .float
    SLe s2 ss' ∧ d'.length = 64 ∧
    ∀ ij (h1 : ij < d'.length) (_ : ij < 64), ∀ e, Good e ss' → ∀ mC, MmaMOK ak e.V m mC →
      SVOK e.V (.flt rk d'[ij])
        (if rk == .bfloat then .flt rk (Float.cvtR .float .bfloat Float.roundBf (mma8 ak fz mC[0]! mC[1]! mC[2]!)[ij]!)
         else .flt rk (mma8 ak fz mC[0]! mC[1]! mC[2]!)[ij]!) := by
  intro ak fz
  by_cases hbf : (rk == .bfloat) = true
  · simp only [hbf, ↓reduceIte] at hd' ⊢
    have hrk_bf : rk = .bfloat := beq_iff_eq.mp hbf
    have hak_f : ak = .float := by simp [ak, hrk_bf]
    have hm_bf := sm_mapM_ok hd'
      (fun x r s => ∀ e, Good e s →
        Int.u64 (r.val e.V 16) = Float.cvtR .float .bfloat Float.roundBf (Int.u64 (x.val e.V 32)))
      (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
      (fun x _ s0 r s1 _ hr => by
        obtain ⟨hf, hob⟩ := sm_liftD_ok hr
        obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
        refine ⟨⟨hs, fun y hy => hob ▸ hy⟩, fun e hg => ?_⟩
        have h16 : (16 : Nat) ≤ 64 := by omega
        have h32 : (32 : Nat) ≤ 64 := by omega
        have heq := u64_opq_eq (o := .mmaCvtBf) h16 h32 h32 h32 (hv e.V e.m0 e.mf hg.1)
        simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat h32] at heq
        exact heq)
    obtain ⟨hle3, hlen3, hval3⟩ := hm_bf
    refine ⟨hle3, by omega, fun ij h1 h2 e hge mC hM => ?_⟩
    have hv3 := hval3 ij h1 (by omega) e hge
    have hdv := hdVal ij (by omega) h2 e (hge.mono hle3) mC hM
    rw [hrk_bf]
    simp only [SVOK, FKind.bits]
    rw [← hdv]
    dsimp only [ak] at hak_f
    rw [hak_f]
    exact congrArg (Val.flt .bfloat) hv3.symm
  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hd' ⊢
    obtain ⟨rfl, rfl⟩ := sm_pure_ok hd'
    have hrk_ak : rk = ak := by
      cases rk
      · rfl
      · exact (hbf rfl).elim
      · rfl
      · cases hdb
    refine ⟨SLe.refl _, hdLen, fun ij h1 h2 e hge mC hM => ?_⟩
    have hdv := hdVal ij h1 h2 e hge mC hM
    simp only [SVOK]
    rw [← hdv]
    dsimp only [ak] at hrk_ak
    rw [← hrk_ak]

private theorem symMmaVecList_eq (rk : FKind) (n : Nat) (v0 v1 : Val) :
    let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
    ((tail.set! 0 v0).set! 1 v1).toList =
      v0 :: v1 :: List.replicate (max n 2 - 2) (.undef (.float rk)) := by
  intro tail
  have hge2 : 2 ≤ max n 2 := Nat.le_max_right n 2
  have hsz_t : tail.size = max n 2 := by simp [tail]
  apply List.ext_getElem
  · simp [hsz_t]; omega
  · intro idx h1 h2
    simp only [Array.getElem_toList, Array.set!]
    match idx with
    | 0 =>
      rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega),
        Array.getElem_setIfInBounds (by simp [hsz_t]; omega)]
      simp
    | 1 =>
      rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega)]
      simp
    | idx + 2 =>
      have hi_lt : idx + 2 < tail.size := by simp [hsz_t] at h1; omega
      rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega),
        Array.getElem_setIfInBounds hi_lt]
      simp [tail]

/-- Soundness of `symMmaAll` against `Combine.mmaAll`. -/
theorem symMmaAll_ok {rk : FKind} {ftz : Bool} {act : Array (Option (Array SV))}
    {outs : Array SV} {ss ss' : SS} (h : (symMmaAll rk ftz act).run ss = .ok (outs, ss')) :
    SLe ss ss' ∧ outs.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ outsC : Array Out, mmaAll rk ftz actC = .ok outsC ∧ outsC.size = SIMD ∧
        ∀ l < SIMD, (act[l]!).isSome = true →
          outsC[l]!.inactive = false ∧ outsC[l]!.approx = false ∧
            SVOK e.V outs[l]! outsC[l]!.val := by
  unfold symMmaAll at h
  cases hsz : (act.size == SIMD) with
  | false =>
    simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    exact (sm_unsup_ok (sm_bind_ok h).choose_spec.choose_spec.1).elim
  | true =>
    simp only [hsz, ↓reduceIte] at h
    cases hdb : (rk == .double) with
    | true =>
      simp only [hdb, ↓reduceIte] at h
      exact (sm_unsup_ok (sm_bind_ok h).choose_spec.choose_spec.1).elim
    | false =>
      simp only [hdb, Bool.false_eq_true, ↓reduceIte] at h
      cases hnone : act.any Option.isNone with
      | true =>
        simp only [hnone, ↓reduceIte] at h
        exact (sm_unsup_ok (sm_bind_ok h).choose_spec.choose_spec.1).elim
      | false =>
        simp only [hnone, Bool.false_eq_true, ↓reduceIte] at h
        have hactSz : act.size = SIMD := beq_iff_eq.mp hsz
        let ak : FKind := if rk == .half then .half else .float
        let fz := ftz && ak == .float
        have hak : ak = .float ∨ ak = .half := by
          dsimp only [ak]; split
          · exact .inr rfl
          · exact .inl rfl
        obtain ⟨⟨m, n⟩, s1, hm, h1⟩ := sm_bind_ok h
        obtain ⟨d, s2, hd, h2⟩ := sm_bind_ok h1
        obtain ⟨d', s3, hd', h3⟩ : ∃ d' s3,
            (if rk == .bfloat then d.mapM (fun x => opq .mmaCvtBf x) else pure d).run s2 = .ok (d', s3) ∧
            (pure ((Array.range SIMD).map fun l =>
              let p0 := fragAt l
              SV.vec (.flt rk d'.toArray[p0]! :: .flt rk d'.toArray[p0 + 1]! :: List.replicate (max n 2 - 2) .unset)) : SM (Array SV)).run s3 = .ok (outs, ss') := by
          by_cases hbf : (rk == .bfloat) = true
          · simp only [hbf, ↓reduceIte] at h2 ⊢; exact sm_bind_ok h2
          · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact sm_bind_ok h2
        obtain ⟨rfl, rfl⟩ := sm_pure_ok h3
        obtain ⟨hle1, _, _, hgather⟩ := symMmaGather_ok hak hactSz hm
        obtain ⟨hle2, hdLen, hdVal⟩ := symMmaFmaLoop_ok hak ftz hd
        obtain ⟨hle3, hd'Len, hd'Val⟩ := symMmaRound_ok hdb hdLen hdVal hd'
        refine ⟨hle1.trans (hle2.trans hle3), by simp, fun e hge actC ha => ?_⟩
        have hnoneC := actOK_any_isNone ha hnone
        obtain ⟨mC, hgatherC, hMC⟩ := hgather e (hge.mono (hle2.trans hle3)) actC ha
        let dC := mma8 ak fz mC[0]! mC[1]! mC[2]!
        let fin (x : UInt64) : Val :=
          if rk == .bfloat then .flt rk (Float.cvtR .float .bfloat Float.roundBf x)
          else .flt rk x
        let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
        let outsC : Array Out := (Array.range SIMD).map fun l =>
          let p0 := fragAt l
          { val := .vec ((tail.set! 0 (fin dC[p0]!)).set! 1 (fin dC[p0 + 1]!)), approx := false }
        refine ⟨outsC, ?_, by simp [outsC], fun l hl _ => ?_⟩
        · rw [mmaAll_eq_foldlM rk ftz actC hnoneC]; dsimp only
          rw [hgatherC]; rfl
        · have hp0 : fragAt l + 1 < 64 := fragAt_lt_63 l hl
          have houtC : outsC[l]! =
              { val := .vec ((tail.set! 0 (fin dC[fragAt l]!)).set! 1 (fin dC[fragAt l + 1]!)), approx := false } := by
            rw [getElem!_pos outsC l (by simp [outsC]; omega)]; simp [outsC]
          have houtS : ((Array.range SIMD).map fun l =>
              let p0 := fragAt l
              SV.vec (.flt rk d'.toArray[p0]! :: .flt rk d'.toArray[p0 + 1]! :: List.replicate (max n 2 - 2) SV.unset))[l]! =
              SV.vec (.flt rk d'.toArray[fragAt l]! :: .flt rk d'.toArray[fragAt l + 1]! :: List.replicate (max n 2 - 2) SV.unset) := by
            rw [getElem!_pos _ l (by simp; omega)]; simp
          rw [houtC, houtS]
          refine ⟨rfl, rfl, ?_⟩
          simp only [SVOK]
          have hv0 : SVOK e.V (.flt rk d'.toArray[fragAt l]!) (fin dC[fragAt l]!) := by
            rw [getElem!_pos d'.toArray (fragAt l) (by simp [hd'Len]; omega), List.getElem_toArray]
            exact hd'Val (fragAt l) (by omega) (by omega) e hge mC hMC
          have hv1 : SVOK e.V (.flt rk d'.toArray[fragAt l + 1]!) (fin dC[fragAt l + 1]!) := by
            rw [getElem!_pos d'.toArray (fragAt l + 1) (by simp [hd'Len]; omega), List.getElem_toArray]
            exact hd'Val (fragAt l + 1) (by omega) hp0 e hge mC hMC
          rw [symMmaVecList_eq rk n (fin dC[fragAt l]!) (fin dC[fragAt l + 1]!)]
          exact ⟨hv0, hv1, svsOK_replicate_unset e.V (max n 2 - 2) _ (by simp)⟩

/-- **Soundness of symbolic SIMD-group collectives (`Simd.symCombine`)**. -/
theorem symCombine_ok {c : Coll} {act : Array (Option (Array SV))} {outs : Array SV} {ss ss' : SS}
    (h : (symCombine c act).run ss = .ok (outs, ss')) :
    SLe ss ss' ∧ outs.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ outsC : Array Out, collAll c actC = .ok outsC ∧ outsC.size = SIMD ∧
        ∀ l < SIMD, (act[l]!).isSome = true →
          (c.kind = .sync ∨ (outsC[l]!.inactive = false ∧ outsC[l]!.approx = false ∧
            SVOK e.V outs[l]! outsC[l]!.val)) := by
  unfold symCombine at h
  cases hsz : (act.size == SIMD) with
  | false =>
    simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
  | true =>
    simp only [hsz, ↓reduceIte, bind, pure_bind] at h
    have hactSz : act.size = SIMD := beq_iff_eq.mp hsz
    by_cases hmma : ∃ rk, c.kind = .mma rk
    · obtain ⟨rk, hk⟩ := hmma
      rw [hk] at h
      simp only [bind, pure_bind] at h
      obtain ⟨hle, hosz, hmma⟩ := symMmaAll_ok h
      refine ⟨hle, hosz, fun e hge actC ha => ?_⟩
      obtain ⟨outsC, hmC, hmCSz, hmCOK⟩ := hmma e hge actC ha
      refine ⟨outsC, ?_, hmCSz, fun l hl hon => .inr (hmCOK l hl hon)⟩
      unfold collAll; rw [hk]; exact hmC
    have hnm : ∀ rk, c.kind ≠ .mma rk := fun rk hk => hmma ⟨rk, hk⟩
    have h' : ((List.range (SIMD / (if c.quad then 4 else SIMD))).foldlM (fun outs gi =>
        symCollSubgroup c act (gi * (if c.quad then 4 else SIMD)) (if c.quad then 4 else SIMD) outs)
        (Array.replicate SIMD .unset)).run ss = .ok (outs, ss') := by
      cases hk : c.kind <;> rw [hk] at h
      all_goals first | exact (hnm _ hk).elim | exact h
    let W := if c.quad then 4 else SIMD
    have hpowW : ∃ m, W = 2 ^ m := by
      cases hc : c.quad with
      | true => exact ⟨2, by simp [W, hc]⟩
      | false => exact ⟨5, by simp [W, hc]; rfl⟩
    have hW32 : W ≤ SIMD := by cases hc : c.quad <;> simp [W, hc, SIMD]
    have hWdiv : SIMD / W * W = SIMD := by cases hc : c.quad <;> simp [W, hc, SIMD]
    have hfold := sm_foldlM_ok (List.range (SIMD / W))
      (fun done acc s => acc.size = SIMD ∧
        ∀ e, Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
          ∃ outsC : Array Out,
            (done.foldlM (fun o gi => collSubgroupC c actC (gi * W) W o) (Array.replicate SIMD default)) = .ok outsC ∧
            outsC.size = SIMD ∧
            ∀ l < done.length * W, (act[l]!).isSome = true →
              c.kind = .sync ∨ (outsC[l]!.inactive = false ∧ outsC[l]!.approx = false ∧
                SVOK e.V acc[l]! outsC[l]!.val))
      (fun done gi rest acc s acc1 s1 hdone hinv hst => by
        have hgi := range_elem hdone
        have hgi_lt : gi < SIMD / W := by
          have := congrArg List.length hdone; simp at this; omega
        have hbound : gi * W + W ≤ SIMD := by
          have : (gi + 1) * W ≤ SIMD / W * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.add_mul, Nat.one_mul, hWdiv] at this; exact this
        obtain ⟨haccSz, hprev⟩ := hinv
        obtain ⟨hle, hacc1Sz, hsub⟩ := symCollSubgroup_ok hactSz hpowW hW32 hbound haccSz hst
        refine ⟨hle, hacc1Sz, fun e hge actC ha => ?_⟩
        obtain ⟨oC0, hoC0, hoC0Sz, hoC0OK⟩ := hprev e (hge.mono hle) actC ha
        obtain ⟨oC1, hoC1, hoC1Sz, hoC1OK⟩ := hsub e hge actC ha oC0 hoC0Sz
        refine ⟨oC1, ?_, hoC1Sz, fun l hl hon => ?_⟩
        · rw [List.foldlM_append, hoC0]
          simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
          rw [hoC1]; rfl
        · simp only [List.length_append, List.length_cons, List.length_nil] at hl
          have hl_lt : l < SIMD := by
            rw [Nat.add_mul, Nat.one_mul, ← hgi] at hl; omega
          have h1' := hoC1OK l hl_lt
          by_cases hlt : l < done.length * W
          · have hnot : ¬ (gi * W ≤ l ∧ l < gi * W + W ∧ (act[l]!).isSome = true) := by rw [hgi]; omega
            simp only [hnot, ↓reduceIte] at h1'
            rw [h1'.1, h1'.2]
            exact hoC0OK l hlt hon
          · have hin : gi * W ≤ l ∧ l < gi * W + W ∧ (act[l]!).isSome = true := by
              rw [Nat.add_mul, Nat.one_mul] at hl; rw [hgi]; exact ⟨by omega, by omega, hon⟩
            simp only [hin, ↓reduceIte] at h1'
            rcases h1' with ⟨hsync, _, _⟩ | hok
            · exact .inl hsync
            · exact .inr hok)
      (List.range (SIMD / W)) [] (Array.replicate SIMD .unset) ss outs ss' rfl
      ⟨by simp, fun _ _ _ _ => ⟨Array.replicate SIMD default, rfl, by simp, fun _ h => by simp at h⟩⟩
      h'
    obtain ⟨hle, hoSz, hres⟩ := hfold
    refine ⟨hle, hoSz, fun e hge actC ha => ?_⟩
    obtain ⟨outsC, hoC, hoCSz, hoCOK⟩ := hres e hge actC ha
    refine ⟨outsC, ?_, hoCSz, fun l hl hon => hoCOK l (by simpa [hWdiv] using hl) hon⟩
    rw [collAll_eq_foldlM c hnm actC]
    exact hoC

/-- For `simdgroup_barrier` (`.sync`), `symCombine` leaves every lane output `.unset`. -/
theorem symCombine_sync {c : Coll} (hsync : c.kind = .sync) {act : Array (Option (Array SV))}
    {outs : Array SV} {ss ss' : SS} (h : (symCombine c act).run ss = .ok (outs, ss')) :
    outs = Array.replicate SIMD .unset := by
  unfold symCombine at h
  cases hsz : (act.size == SIMD) with
  | false =>
    simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    exact (sm_unsup_ok (sm_bind_ok h).choose_spec.choose_spec.1).elim
  | true =>
    simp only [hsz, hsync, ↓reduceIte, bind, pure_bind] at h
    have hfold : ∀ (gs : List Nat) (acc : Array SV) (s s' : SS) (r : Array SV),
        (gs.foldlM (fun o gi => symCollSubgroup c act (gi * (if c.quad then 4 else SIMD))
          (if c.quad then 4 else SIMD) o) acc).run s = .ok (r, s') → r = acc := by
      intro gs
      induction gs with
      | nil => intro acc s s' r hr; exact (sm_pure_ok hr).1
      | cons gi rest ih =>
        intro acc s s' r hr
        simp only [List.foldlM_cons] at hr
        obtain ⟨acc1, s1, h1, h2⟩ := sm_bind_ok hr
        unfold symCollSubgroup at h1
        dsimp only at h1
        split at h1
        · obtain ⟨rfl, rfl⟩ := sm_pure_ok h1
          exact ih acc1 s1 s' r h2
        · simp only [hsync] at h1
          obtain ⟨rfl, rfl⟩ := sm_pure_ok h1
          exact ih acc1 s1 s' r h2
    exact hfold _ _ _ _ _ h

end AIRLean.Prove



