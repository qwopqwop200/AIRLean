import AIRLean.Prove.SimdSemReduce
import AIRLean.Prove.SimdSemMma

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Group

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

def symArg (act : Array (Option (Array SV))) (l k : Nat) : SM SV :=
  match act[l]? with
  | some (some a) => match a[k]? with | some v => pure v | none => unsup "missing collective operand"
  | _ => unsup "operand of an inactive lane"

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



