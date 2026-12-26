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

/-! ## `iteSV`, `selectActiveLane`, and `collAll` structural helpers -/

private theorem actOK_on {V : Nat → PBV} {act : Array (Option (Array SV))}
    {actC : Array (Option (Array Val))} (ha : ActOK V act actC) (l : Nat) :
    (act[l]?.getD none).isSome = (match actC[l]? with | some (some _) => true | _ => false) := by
  obtain ⟨hsz1, hsz2, hlanes⟩ := ha
  by_cases hl : l < SIMD
  · have h := hlanes l hl
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
    rw [getElem!_pos act l (by omega), getElem!_pos actC l (by omega)] at h
    cases h1 : act[l]'(by omega) <;> cases h2 : actC[l]'(by omega) <;> rw [h1, h2] at h <;> first | rfl | exact h.elim
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]; rfl

private theorem actOK_lane_some {V : Nat → PBV} {act : Array (Option (Array SV))}
    {actC : Array (Option (Array Val))} (ha : ActOK V act actC) {l : Nat} {a : Array SV}
    (hactl : act[l]? = some (some a)) :
    l < SIMD ∧ ∃ ac : Array Val, actC[l]? = some (some ac) ∧ a.size = ac.size ∧ SVsOK V a.toList ac.toList := by
  obtain ⟨hsz1, hsz2, hlanes⟩ := ha
  have hl : l < SIMD := by cases Nat.lt_or_ge l SIMD with | inl h => exact h | inr h => simp [Array.getElem?_eq_none (by omega : act.size ≤ l)] at hactl
  have hok := hlanes l hl
  rw [Array.getElem?_eq_getElem (by omega)] at hactl
  rw [getElem!_pos act l (by omega), Option.some.inj hactl, getElem!_pos actC l (by omega)] at hok
  cases h2 : actC[l]'(by omega) with
  | none => rw [h2] at hok; exact hok.elim
  | some ac =>
    rw [h2] at hok
    exact ⟨hl, ac, by rw [Array.getElem?_eq_getElem (by omega), h2], by simpa using SVsOK.length hok, hok⟩

private theorem sm_ite_wrap_ok {e : SEnv} {c a b : Arg} {w : Nat} (side : Bool)
    {r : SV} {s0 s1 : SS} (ctor : Arg → SV)
    (h : (do let res ← ite w c a b; pure (ctor res)).run s0 = .ok (r, s1))
    (hSV : ∀ x y v, x.val e.V w = y.val e.V w → SVOK e.V (ctor x) v → SVOK e.V (ctor y) v) :
    SLe s0 s1 ∧ (Good e s1 → ((c.val e.V 1).getLsbD 0 = side) →
      ∀ v, SVOK e.V (if side then ctor a else ctor b) v → SVOK e.V r v) := by
  obtain ⟨res, s', h1, h2⟩ := sm_bind_ok h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
  obtain ⟨hle, hv⟩ := sm_ite_ok h1
  refine ⟨hle, fun hg hside v hv0 => ?_⟩
  have hv' := hv e hg; rw [hside] at hv'
  cases side <;> exact hSV _ _ v hv'.symm hv0

mutual
private theorem iteSV_ok_side {e : SEnv} {c : Arg} (side : Bool) :
    ∀ {x y r : SV} {s0 s1 : SS},
      (iteSV c x y).run s0 = .ok (r, s1) →
      SLe s0 s1 ∧ (Good e s1 → ((c.val e.V 1).getLsbD 0 = side) →
        ∀ v, SVOK e.V (if side then x else y) v → SVOK e.V r v)
  | .int w a, .int w' b, r, s0, s1, h => by
    unfold iteSV at h; dsimp only at h
    obtain ⟨hw, h'⟩ := sm_ite_unsup_ok h; obtain rfl := beq_iff_eq.mp hw
    exact sm_ite_wrap_ok side (.int w) h' (fun _ _ _ hEq hv => by simpa [SVOK, hEq] using hv)
  | .flt k a, .flt k' b, r, s0, s1, h => by
    unfold iteSV at h; dsimp only at h
    obtain ⟨hk, h'⟩ := sm_ite_unsup_ok h; cases fkind_beq hk
    exact sm_ite_wrap_ok side (.flt k) h' (fun _ _ _ hEq hv => by simpa [SVOK, hEq] using hv)
  | .ptr as al a, .ptr as' al' b, r, s0, s1, h => by
    unfold iteSV at h
    by_cases hsame : (as == as' && al == al') = true
    · simp only [hsame, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hsame; obtain ⟨rfl, rfl⟩ := hsame
      exact sm_ite_wrap_ok side (.ptr as al) h (fun _ _ _ hEq hv => by simpa [SVOK, hEq] using hv)
    · simp only [Bool.eq_false_iff.mpr hsame, Bool.false_eq_true, ↓reduceIte] at h
      cases c with
      | node _ => exact (sm_unsup_ok h).elim
      | imm n =>
        obtain ⟨rfl, rfl⟩ := sm_pure_ok h
        refine ⟨SLe.refl _, fun _ hside v hv0 => ?_⟩
        simp only [Arg.val, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero, Nat.pow_one, Nat.mod_mod] at hside
        cases side <;> simp_all
  | .vec xs, .vec ys, r, s0, s1, h => by
    unfold iteSV at h; dsimp only at h
    obtain ⟨_, h⟩ := sm_ite_unsup_ok h
    obtain ⟨zs, _, h1, h2⟩ := sm_bind_ok h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
    obtain ⟨hle, hok⟩ := iteSVList_ok_side side h1
    refine ⟨hle, fun hg hside v hv0 => ?_⟩
    cases side <;> (cases v with | vec vs => exact hok hg hside vs.toList hv0 | _ => exact hv0.elim)
  | .agg xs, .agg ys, r, s0, s1, h => by
    unfold iteSV at h; dsimp only at h
    obtain ⟨_, h⟩ := sm_ite_unsup_ok h
    obtain ⟨zs, _, h1, h2⟩ := sm_bind_ok h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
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
    unfold iteSV.iteSVList at h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, fun _ _ _ hvs => by cases side <;> exact hvs⟩
  | x :: xs, y :: ys, zs, s0, s1, h => by
    unfold iteSV.iteSVList at h
    obtain ⟨z, sA, h1, h2⟩ := sm_bind_ok h; obtain ⟨zt, sB, h3, h4⟩ := sm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
    obtain ⟨le1, hok1⟩ := iteSV_ok_side side h1; obtain ⟨le2, hok2⟩ := iteSVList_ok_side side h3
    refine ⟨le1.trans le2, fun hg hside vs hvs => ?_⟩
    cases vs with
    | nil => cases side <;> exact hvs.elim
    | cons v vs => cases side <;> exact ⟨hok1 (hg.mono le2) hside v hvs.1, hok2 hg hside vs hvs.2⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => (sm_unsup_ok h).elim
end

private theorem iteSV_ok_left {e : SEnv} {c : Arg} {x y r : SV} {s0 s1 : SS}
    (h : (iteSV c x y).run s0 = .ok (r, s1)) (hg : Good e s1) (hc : holds e.V c)
    {v : Val} (hv : SVOK e.V x v) : SVOK e.V r v :=
  (iteSV_ok_side (e := e) true h).2 hg hc v hv

private theorem iteSV_ok_right {e : SEnv} {c : Arg} {x y r : SV} {s0 s1 : SS}
    (h : (iteSV c x y).run s0 = .ok (r, s1)) (hg : Good e s1) (hc : ¬ holds e.V c)
    {v : Val} (hv : SVOK e.V y v) : SVOK e.V r v :=
  (iteSV_ok_side (e := e) false h).2 hg (Bool.eq_false_iff.mpr hc) v hv

private theorem eq_imm_holds_iff {target eqA : Arg} {n : Nat} (hn : n < 2 ^ 64) {s s' : SS}
    (h : (eqN 64 target (.imm n)).run s = .ok (eqA, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (holds e.V eqA ↔ (target.val e.V 64).toNat = n) := by
  obtain ⟨hle, hv⟩ := sm_eq_ok h
  refine ⟨hle, fun e hg => ?_⟩
  rw [hv e hg]
  have himm : ((Arg.imm n).val e.V 64).toNat = n := by simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  exact ⟨fun hbv => by rw [hbv, himm], fun hnat => BitVec.eq_of_toNat_eq (by rw [himm]; exact hnat)⟩

private theorem selectActiveLane_ok {e : SEnv} {g W : Nat} (hW : W ≤ 32) {target : Arg}
    {alanes : List Nat} (hmem : ∀ l ∈ alanes, g ≤ l ∧ l < g + W)
    {valOf : Nat → SM SV} {P : Nat → SV → Prop}
    (hP : ∀ l x r, (∀ v, SVOK e.V x v → SVOK e.V r v) → P l x → P l r)
    (hval : ∀ l ∈ alanes, ∀ s sv s', (valOf l).run s = .ok (sv, s') → SLe s s' ∧ (Good e s' → P l sv))
    {ss ss' : SS} {acc : SV} {hit : Arg}
    (h : (selectActiveLane g target alanes valOf).run ss = .ok ((acc, hit), ss')) :
    SLe ss ss' ∧ (Good e ss' →
      (holds e.V hit ↔ ∃ l ∈ alanes, (target.val e.V 64).toNat = l - g) ∧
      (∀ l ∈ alanes, (target.val e.V 64).toNat = l - g → P l acc)) := by
  unfold selectActiveLane at h
  cases alanes with
  | nil => exact (sm_unsup_ok h).elim
  | cons l0 rest =>
    obtain ⟨hit0, s1, h1, h2⟩ := sm_bind_ok h; obtain ⟨acc0, s2, h3, h4⟩ := sm_bind_ok h2
    obtain ⟨le1, hv1⟩ := eq_imm_holds_iff (by have := hmem l0 (.head _); omega) h1
    obtain ⟨le2, hacc0⟩ := hval l0 (.head _) s1 acc0 s2 h3
    have hfold := sm_foldlM_ok rest
      (fun done p s => Good e s →
        (holds e.V p.2 ↔ ∃ l ∈ l0 :: done, (target.val e.V 64).toNat = l - g) ∧
        (∀ l ∈ l0 :: done, (target.val e.V 64).toNat = l - g → P l p.1))
      (fun done l _ p s p1 s' hdone hinv hst => by
        have hl_in : l ∈ l0 :: rest := .tail _ (by rw [← hdone]; exact List.mem_append_right _ (.head _))
        obtain ⟨eqA, sA, hA, hB⟩ := sm_bind_ok hst; obtain ⟨hit', sB, hC, hD⟩ := sm_bind_ok hB
        obtain ⟨vl, sC, hE, hF⟩ := sm_bind_ok hD; obtain ⟨acc', sD, hG, hH⟩ := sm_bind_ok hF
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hH
        obtain ⟨leA, hvA⟩ := eq_imm_holds_iff (by have := hmem l hl_in; omega) hA
        obtain ⟨leB, hvOr⟩ := sm_or1_ok hC
        obtain ⟨leC, hvl⟩ := hval l hl_in sB vl sC hE
        have leD : SLe sC s' := (iteSV_ok_side (e := e) true hG).1
        refine ⟨leA.trans (leB.trans (leC.trans leD)), fun hge => ?_⟩
        have hgeC := hge.mono leD; have hgeB := hgeC.mono leC
        have hgeA := hgeB.mono leB; have hge0 := hgeA.mono leA
        obtain ⟨hhit0, hacc0'⟩ := hinv hge0
        have heq_iff := hvA e hgeA
        refine ⟨?_, ?_⟩
        · rw [hvOr e hgeB, hhit0, heq_iff]
          constructor
          · rintro (⟨lx, hlx, htx⟩ | htl)
            · exact ⟨lx, by simp only [List.mem_cons, List.mem_append] at hlx ⊢; grind, htx⟩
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
                · exact .tail _ (hdone ▸ List.mem_append_left _ h1')
                · rw [h2']; exact hl_in)
              have hb2 := hmem l hl_in; omega
            subst hlx_eq
            exact hP lx vl acc' (fun _ hv => iteSV_ok_left hG hge (heq_iff.mpr hlt) hv) (hvl hgeC)
          · have hlx_old : lx ∈ l0 :: done := by
              rcases hlx with h0 | h1' | h2'
              · rw [h0]; exact .head _
              · exact .tail _ h1'
              · exact absurd (h2' ▸ htx) hlt
            exact hP lx p.1 acc' (fun _ hv => iteSV_ok_right hG hge (fun h => hlt (heq_iff.mp h)) hv) (hacc0' lx hlx_old htx))
      rest [] (acc0, hit0) s2 (acc, hit) ss' rfl
      (fun hge => ⟨by simpa using hv1 e (hge.mono le2), fun lx hlx _ => by
        simp only [List.mem_singleton] at hlx; subst hlx; exact hacc0 hge⟩) h4
    exact ⟨le1.trans (le2.trans hfold.1), hfold.2⟩

private theorem bind_ite_eq {α β : Type} (p : Prop) [Decidable p] (t e : R α) (f : α → R β) :
    ((if p then t else e) >>= f) = if p then (t >>= f) else (e >>= f) := by split <;> rfl

private theorem r_bind_congr {α β : Type} (m : R α) {f g : α → R β} (h : ∀ a, f a = g a) :
    (m >>= f) = (m >>= g) := congrArg (Bind.bind m) (funext h)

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
          argAt (g + si.toNat) (if fill = true then 1 else 0) >>= fun v => pure ({ val := v } : Out)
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
  intro W; unfold collAll
  split; · rename_i rk hck; exact absurd hck (hmma rk)
  dsimp only
  rw [bind_pure, forIn_range_except_eq (f := fun gi outs => collSubgroupC c act (gi * W) W outs)]
  intro gi outs; unfold collSubgroupC; dsimp only [W]
  rw [List.filter_congr (q := cOn act) fun l _ => by unfold cOn; cases act[l]? with | none => rfl | some o => cases o <;> rfl]
  cases (List.range' (gi * (if c.quad = true then 4 else SIMD)) (if c.quad = true then 4 else SIMD)).filter (cOn act) with
  | nil => rfl
  | cons l0 ls =>
    have hfor_set : ∀ (lanes : List Nat) (f : Nat → Out) (o : Array Out),
        (forIn (m := R) lanes o fun l acc => pure (.yield (acc.set! l (f l)))) =
          pure (lanes.foldl (fun acc l => acc.set! l (f l)) o) := by
      intro lanes f; induction lanes with
      | nil => intro _; rfl
      | cons l ls ih => intro o; simp only [List.forIn_cons, List.foldl_cons, pure, Except.pure, bind, Except.bind]; exact ih _
    dsimp only
    cases hck : c.kind with
    | mma rk => exact absurd hck (hmma rk)
    | sync => rfl
    | reduce _ _ | scan _ _ _ =>
      unfold cOn cArg; simp only [bind_assoc, pure_bind]
      exact r_bind_congr _ fun _ => r_bind_congr _ fun _ => by rw [hfor_set, pure_bind]
    | any | all =>
      unfold cArg; simp only [bind_assoc, pure_bind]; congr 1
      · rw [← forIn_list_except]; congr 1; funext l r; simp only [bind_assoc, pure_bind]; rfl
      · funext _; rw [hfor_set, pure_bind]
    | ballot _ | activeMask _ =>
      unfold cArg; simp only [bind_assoc, pure_bind]; congr 1
      · rw [← forIn_list_except]; congr 1; funext l b; simp only [bind_assoc, pure_bind, bind_ite_eq]; rfl
      · funext _; rw [hfor_set, pure_bind]
    | isFirst => simp only [pure_bind, hfor_set]
    | broadcastFirst =>
      unfold cArg; simp only [bind_assoc, pure_bind]
      exact r_bind_congr _ fun _ => by rw [hfor_set, pure_bind]
    | shuffle | broadcast | shuffleXor | rotateDown | rotateUp =>
      dsimp only; rw [← forIn_list_except]; congr 1; congr 1; funext l o
      unfold collShuffleLaneC cArg cOn; simp only [hck, bind_assoc, pure_bind, bind_ite_eq]; rfl
    | shuffleDown | shuffleUp =>
      dsimp only; rw [← forIn_list_except]; congr 1; congr 1; funext l o
      unfold collShuffleLaneC; simp only [hck, bind_assoc, pure_bind]
      exact r_bind_congr _ fun _ => r_bind_congr _ fun _ => r_bind_congr _ fun _ =>
        match_src_yield_eq (cf := false) (cOn act) (cArg act) (cArg act l 1) _
    | fillUp cf | fillDown cf =>
      dsimp only; rw [← forIn_list_except]; congr 1; congr 1; funext l o
      unfold collShuffleLaneC cFillMod cArg cOn; simp only [hck, bind_assoc, pure_bind, ↓reduceIte]
      refine r_bind_congr _ fun _ => r_bind_congr _ fun _ => r_bind_congr _ fun _ => ?_
      rcases act[l]? with _ | (_ | a)
      · simp only [pure_bind]; exact match_src_yield_eq (cf := cf) (cOn act) (cArg act) _ _
      · simp only [pure_bind]; exact match_src_yield_eq (cf := cf) (cOn act) (cArg act) _ _
      · by_cases hgt : a.size > 3
        · simp only [hgt, ↓reduceIte, bind_assoc]
          exact r_bind_congr _ fun _ => r_bind_congr _ fun _ => match_src_yield_eq (cf := cf) (cOn act) (cArg act) _ _
        · simp only [hgt, ↓reduceIte, pure_bind]; exact match_src_yield_eq (cf := cf) (cOn act) (cArg act) _ _

private theorem foldl_set!_size {α : Type} [Inhabited α] (lanes : List Nat) (f : Nat → α) (o : Array α) :
    (lanes.foldl (fun a l => a.set! l (f l)) o).size = o.size := by
  induction lanes generalizing o with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih, Array.size_set!]

private theorem foldl_set!_get! {α : Type} [Inhabited α] (lanes : List Nat) (f : Nat → α)
    (o : Array α) (hl : ∀ l ∈ lanes, l < o.size) (j : Nat) (hj : j < o.size) :
    (lanes.foldl (fun a l => a.set! l (f l)) o)[j]! = if j ∈ lanes then f j else o[j]! := by
  induction lanes generalizing o with
  | nil => simp
  | cons l ls ih =>
    simp only [List.foldl_cons]
    rw [ih (o.set! l (f l)) (fun x hx => by rw [Array.size_set!]; exact hl x (.tail _ hx)) (by rw [Array.size_set!]; exact hj)]
    by_cases hmem : j ∈ ls
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false]
      by_cases hjl : j = l
      · subst hjl; simp only [↓reduceIte, ProofUtil.array_getElem!_set!_self hj]
      · simp only [hjl, ↓reduceIte, ProofUtil.array_getElem!_set!_ne _ hjl]

private theorem mem_range'_iff {g W l : Nat} : l ∈ List.range' g W ↔ g ≤ l ∧ l < g + W := by
  rw [List.mem_range'_1]

private theorem symArg_ok_iff {act : Array (Option (Array SV))} {l k : Nat} {sv : SV} {s s' : SS} :
    (symArg act l k).run s = .ok (sv, s') ↔ s' = s ∧ ∃ a, act[l]? = some (some a) ∧ a[k]? = some sv := by
  unfold symArg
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

private theorem arg_pure_state {act : Array (Option (Array SV))} {l k : Nat} {sv : SV} {s s' : SS}
    (h : (symArg act l k).run s = .ok (sv, s')) : s' = s := (symArg_ok_iff.mp h).1

private theorem sm_arg_ok {act : Array (Option (Array SV))} {actC : Array (Option (Array Val))}
    {V : Nat → PBV} (ha : ActOK V act actC) {l k : Nat} {sv : SV} {s s' : SS}
    (h : (symArg act l k).run s = .ok (sv, s')) :
    s' = s ∧ l < SIMD ∧ (act[l]!).isSome = true ∧
    ∃ vc : Val, cArg actC l k = .ok vc ∧ SVOK V sv vc := by
  obtain ⟨rfl, as, h1, h2⟩ := symArg_ok_iff.mp h
  obtain ⟨hl, ac, h1C, hlen, hok⟩ := actOK_lane_some ha h1
  have hk : k < as.size := by cases Nat.lt_or_ge k as.size with | inl h => exact h | inr h => simp [Array.getElem?_eq_none h] at h2
  have hsv : as[k] = sv := by simpa [Array.getElem?_eq_getElem hk] using h2
  have hactl : (act[l]!).isSome = true := by
    rw [getElem!_pos act l (by rw [ha.1]; exact hl)]
    rw [Array.getElem?_eq_getElem (by rw [ha.1]; exact hl)] at h1; rw [Option.some.inj h1]; rfl
  refine ⟨rfl, hl, hactl, ac[k]'(by omega), by unfold cArg; rw [h1C]; dsimp only; rw [Array.getElem?_eq_getElem (by omega)]; rfl, ?_⟩
  have := SVsOK.getElem hok k (by simpa using hk) (by simp; omega)
  simpa [Array.getElem_toList, hsv] using this

private theorem zext_toNat_u64 {iw : Nat} (hiw0 : 0 < iw) (hiw64 : iw ≤ 64) {ia idx64 : Arg}
    {s s' : SS} (h : (zextTo64 iw ia).run s = .ok (idx64, s')) :
    SLe s s' ∧ ∀ e, Good e s' → (idx64.val e.V 64).toNat = (ia.val e.V iw).toNat := by
  unfold zextTo64 at h
  by_cases hlt : iw < 64
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨hf, hob⟩ := sm_liftD_ok h; obtain ⟨hs, hv⟩ := zext_val hf
    exact ⟨⟨hs, fun _ hx => hob ▸ hx⟩, fun e hg => by rw [hv e.V e.m0 e.mf hg.1, BitVec.toNat_setWidth_of_le hiw64]⟩
  · simp only [hlt, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    obtain rfl : iw = 64 := by omega
    exact ⟨SLe.refl _, fun _ _ => rfl⟩

private theorem selectActiveLane_arg0_ok {act : Array (Option (Array SV))} (_hactSz : act.size = SIMD)
    {g W : Nat} (hW32 : W ≤ SIMD) (_hgW : g + W ≤ SIMD)
    {alanes : List Nat}
    (hal : ∀ sl, sl ∈ alanes ↔ g ≤ sl ∧ sl < g + W ∧ (act[sl]!).isSome = true)
    {target : Arg} {s0 s1 : SS} {v : SV} {hit : Arg}
    (h : (selectActiveLane g target alanes (symArg act · 0)).run s0 = .ok ((v, hit), s1)) :
    SLe s0 s1 ∧ ∀ e, Good e s1 → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      (holds e.V hit ↔ ∃ sl ∈ alanes, (target.val e.V 64).toNat = sl - g) ∧
      ∀ sl ∈ alanes, (target.val e.V 64).toNat = sl - g →
        ∃ vc : Val, cArg actC sl 0 = .ok vc ∧ SVOK e.V v vc := by
  have hmem : ∀ sl ∈ alanes, g ≤ sl ∧ sl < g + W := fun sl hsl => by have := (hal sl).mp hsl; exact ⟨this.1, this.2.1⟩
  have hle : SLe s0 s1 := (selectActiveLane_ok
    (e := ⟨fun _ => { w := 1, bv := 0#1 }, fun _ => 0, fun _ => 0⟩) (hW := hW32) (hmem := hmem)
    (P := fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hm => ⟨by rw [arg_pure_state hm]; exact SLe.refl _, fun _ => trivial⟩) h).1
  refine ⟨hle, fun e hge actC ha => (selectActiveLane_ok (e := e) (hW := hW32) (hmem := hmem)
    (P := fun sl sv => ∃ vc, cArg actC sl 0 = .ok vc ∧ SVOK e.V sv vc)
    (fun _ _ _ himp ⟨vc, hvc, hok⟩ => ⟨vc, hvc, himp vc hok⟩)
    (fun _ _ _ _ _ hm => by obtain ⟨rfl, _, _, vc, hvc, hok⟩ := sm_arg_ok ha hm; exact ⟨SLe.refl _, fun _ => ⟨vc, hvc, hok⟩⟩)
    h).2 hge⟩

/-! ## Shuffle, rotate, and fill-lane soundness -/

private theorem collShuffleLaneC_tail_ok {actC : Array (Option (Array Val))} {g W : Nat}
    {vC : Val} {si : Int} {fill : Bool} {fallback : R Val}
    (hlo : 0 ≤ si) (hhi : si < W) (hon : cOn actC (g + si.toNat) = true)
    (hv : cArg actC (g + si.toNat) (if fill then 1 else 0) = .ok vC) :
    (if 0 ≤ si ∧ si < W ∧ cOn actC (g + si.toNat) = true then do
       pure { val := ← cArg actC (g + si.toNat) (if fill then 1 else 0) }
     else do
       pure { val := ← fallback, inactive := true } : R Out) =
      .ok { val := vC } := by
  simp only [hlo, hhi, hon, and_self, ↓reduceIte]
  change (cArg actC (g + si.toNat) (if fill then 1 else 0) >>= _) = _; rw [hv]; rfl

private theorem collShuffleLaneC_nat_ok {actC : Array (Option (Array Val))} {g W : Nat}
    {vC : Val} {si : Nat} {fallback : R Val} (hsiW : si < W) (hon : cOn actC (g + si) = true)
    (hv : cArg actC (g + si) 0 = .ok vC) :
    (if (0 : Int) ≤ (si : Int) ∧ (si : Int) < W ∧ cOn actC (g + ((si : Int)).toNat) = true then do
       pure { val := ← cArg actC (g + ((si : Int)).toNat) (if false then 1 else 0) }
     else do
       pure { val := ← fallback, inactive := true } : R Out) =
      .ok { val := vC } :=
  collShuffleLaneC_tail_ok (fill := false) (fallback := fallback) (Int.natCast_nonneg si) (Int.ofNat_lt.mpr hsiW) (by simpa using hon) (by simpa using hv)

private theorem u64_imm_toNat {iw d : Nat} (hiw64 : iw ≤ 64) (hd_lt : d < 2 ^ iw) (V : Nat → PBV) :
    (Int.u64 ((Arg.imm d).val V iw)).toNat = d := by
  rw [u64_toNat hiw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt

private theorem fillModulo_ok {act : Array (Option (Array SV))} (hactSz : act.size = SIMD)
    {W l m0 : Nat} (hl_lt : l < SIMD) {s s2 : SS}
    (hM0 : (fillModulo act W l).run s = .ok (m0, s2)) :
    s2 = s ∧ ∀ (e : SEnv) (actC : Array (Option (Array Val))), ActOK e.V act actC →
      cFillMod actC W l = .ok m0 := by
  unfold fillModulo at hM0
  rcases hactl : act[l]? with _ | (_ | a)
  · rw [hactl] at hM0; obtain ⟨rfl, rfl⟩ := sm_pure_ok hM0
    refine ⟨rfl, fun e actC ha => ?_⟩
    unfold cFillMod; have h1' := actOK_on ha l; rw [hactl] at h1'
    split at h1' <;> simp_all <;> rfl
  · rw [hactl] at hM0; obtain ⟨rfl, rfl⟩ := sm_pure_ok hM0
    refine ⟨rfl, fun e actC ha => ?_⟩
    unfold cFillMod; have h1' := actOK_on ha l; rw [hactl] at h1'
    split at h1' <;> simp_all <;> rfl
  · rw [hactl] at hM0; dsimp only at hM0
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
            simp only [hmcond, ↓reduceIte] at hM0; obtain ⟨rfl, rfl⟩ := sm_pure_ok hM0
            simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hmcond
            obtain ⟨⟨_, hmw64⟩, hmv_lt⟩ := hmcond
            refine ⟨rfl, fun e actC ha => ?_⟩
            obtain ⟨_, ac, h2', hlen, hok⟩ := actOK_lane_some ha hactl
            unfold cFillMod; rw [h2']; dsimp only; simp only [show ac.size > 3 by omega, ↓reduceIte]
            have hok3 := SVsOK.getElem hok 3 (by simp; omega) (by simp; omega)
            rw [getElem!_pos a 3 (by omega)] at ha3; simp only [Array.getElem_toList, ha3] at hok3
            have hcarg3 : cArg actC l 3 = .ok (.int mw (Int.u64 ((Arg.imm m0).val e.V mw))) := by
              unfold cArg; rw [h2']; dsimp only; rw [Array.getElem?_eq_getElem (by omega), hok3]; rfl
            rw [hcarg3, r_bind_ok, index, u64_imm_toNat hmw64 hmv_lt]; rfl
      | _ => rw [ha3] at hM0; exact (sm_unsup_ok hM0).elim
    · simp only [hgt3, ↓reduceIte] at hM0; obtain ⟨rfl, rfl⟩ := sm_pure_ok hM0
      refine ⟨rfl, fun e actC ha => ?_⟩
      obtain ⟨_, ac, h2', hlen, _⟩ := actOK_lane_some ha hactl
      unfold cFillMod; rw [h2']; dsimp only; simp only [show ¬ ac.size > 3 by omega, ↓reduceIte]; rfl

private theorem fillRead_ok {act : Array (Option (Array SV))} {g W : Nat} {si : Int} {fill : Bool}
    {res : SV} {s s' : SS}
    (hB2' : (if (0 ≤ si && si < W && (act[g + si.toNat]?.getD none).isSome) = true then
      symArg act (g + si.toNat) (if fill then 1 else 0)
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
    exact ⟨by unfold cOn; rw [← actOK_on ha]; exact hsf.2, vC, hvC, hokv⟩
  · simp only [hsf] at hB2'; exact (sm_unsup_ok hB2').elim

private theorem symCollFillLane_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (_hW32 : W ≤ SIMD) (_hgW : g + W ≤ SIMD)
    {alanes : List Nat} {l : Nat} (hl_lt : l < SIMD)
    {own res : SV} {s s' : SS}
    (hOwn : (symArg act l 0).run s = .ok (own, s))
    (hck_f : (match c.kind with | .fillUp _ | .fillDown _ => true | _ => false) = true)
    (hRes : (symCollShuffleLane c act g W alanes own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  have hbody : ∀ (isUp : Bool) (cf : Bool), c.kind = (if isUp then .fillUp cf else .fillDown cf) →
      SLe s s' ∧ ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
    intro isUp cf hck
    unfold symCollShuffleLane at hRes
    have hck_body : (do
        let .int iw (.imm d) ← symArg act l 2 | unsup "SIMD shuffle_and_fill non-constant delta"
        unless okW iw && d < 2 ^ iw do unsup "SIMD shuffle_and_fill delta"
        let m0 ← fillModulo act W l
        let m := if m0 == 0 then W else m0
        let base := (l - g) / m * m
        let kk := (l - g) - base
        let (si, fill) : Int × Bool :=
          if isUp then
            if kk ≥ d then (((base + kk - d : Nat) : Int), false) else ((base : Int) + kk - d + m, true)
          else
            if kk + d < m then (((base + kk + d : Nat) : Int), false) else ((base : Int) + kk + d - m, true)
        if 0 ≤ si && si < W && (act[g + si.toNat]?.getD none).isSome then
          symArg act (g + si.toNat) (if fill then 1 else 0)
        else unsup "SIMD shuffle_and_fill reads inactive or out-of-range lane").run s = .ok (res, s') := by
      cases isUp <;> simp only [↓reduceIte, Bool.false_eq_true] at hck ⊢ <;> rw [hck] at hRes <;> exact hRes
    obtain ⟨sv2, s1, hA2, hB1⟩ := sm_bind_ok hck_body
    have hs1 := arg_pure_state hA2; subst s1
    cases sv2 with
    | int iw ia =>
      cases ia with
      | node _ => exact (sm_unsup_ok hB1).elim
      | imm d =>
        dsimp only at hB1
        obtain ⟨hdcond, hB1'⟩ := sm_ite_unsup_ok hB1
        simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hdcond
        obtain ⟨⟨_, hiw64⟩, hd_lt⟩ := hdcond
        obtain ⟨m0, s2, hM0, hB2⟩ := sm_bind_ok hB1'
        obtain ⟨hs2, hm0C⟩ := fillModulo_ok hactSz hl_lt hM0; subst s2
        let m := if m0 == 0 then W else m0
        let base := (l - g) / m * m
        let kk := (l - g) - base
        let sf : Int × Bool :=
          if isUp then
            if kk ≥ d then (((base + kk - d : Nat) : Int), false) else ((base : Int) + kk - d + m, true)
          else
            if kk + d < m then (((base + kk + d : Nat) : Int), false) else ((base : Int) + kk + d - m, true)
        obtain ⟨hsR, hlo, hhi, hread⟩ := fillRead_ok (si := sf.1) (fill := sf.2) hB2; subst hsR
        refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a2C, ha2C, hok2⟩ := sm_arg_ok ha hA2
        obtain ⟨honC, vC, hvC, hokv⟩ := hread e actC ha
        have ha2_eq : a2C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok2
        have hd_u64 := u64_imm_toNat hiw64 hd_lt e.V
        refine ⟨vC, ?_, hokv⟩
        unfold collShuffleLaneC
        cases isUp with
        | true =>
          simp only [↓reduceIte] at hck
          rw [hck]; dsimp only
          rw [hownC, r_bind_ok, ha2C, ha2_eq, r_bind_ok]
          change (Except.ok (Int.u64 ((Arg.imm d).val e.V iw)).toNat >>= _) = _
          rw [hd_u64, r_bind_ok, hm0C e actC ha, r_bind_ok]
          change (pure (if kk ≥ d then some _ else some _) >>= _) = _
          rw [pure_bind]
          by_cases hcond : kk ≥ d
          · simp only [sf, hcond, ↓reduceIte] at hlo hhi honC hvC ⊢
            exact collShuffleLaneC_tail_ok (fill := false) hlo hhi honC hvC
          · simp only [sf, hcond, ↓reduceIte] at hlo hhi honC hvC ⊢
            exact collShuffleLaneC_tail_ok (fill := true) hlo hhi honC hvC
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hck
          rw [hck]; dsimp only
          rw [hownC, r_bind_ok, ha2C, ha2_eq, r_bind_ok]
          change (Except.ok (Int.u64 ((Arg.imm d).val e.V iw)).toNat >>= _) = _
          rw [hd_u64, r_bind_ok, hm0C e actC ha, r_bind_ok]
          change (pure (if kk + d < m then some _ else some _) >>= _) = _
          rw [pure_bind]
          by_cases hcond : kk + d < m
          · simp only [sf, hcond, Bool.false_eq_true, ↓reduceIte] at hlo hhi honC hvC ⊢
            exact collShuffleLaneC_tail_ok (fill := false) hlo hhi honC hvC
          · simp only [sf, hcond, Bool.false_eq_true, ↓reduceIte] at hlo hhi honC hvC ⊢
            exact collShuffleLaneC_tail_ok (fill := true) hlo hhi honC hvC
    | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hB1).elim
  cases hck : c.kind with
  | fillUp cf => exact hbody true cf hck
  | fillDown cf => exact hbody false cf hck
  | _ => rw [hck] at hck_f; cases hck_f

private theorem cOn_cArg_of_mem {act : Array (Option (Array SV))} (hactSz : act.size = SIMD)
    {actC : Array (Option (Array Val))} {V : Nat → PBV} (ha : ActOK V act actC)
    {g W sl : Nat} (hgW : g + W ≤ SIMD) {vC : Val}
    (hsl : g ≤ sl ∧ sl < g + W ∧ (act[sl]!).isSome = true) (hvC : cArg actC sl 0 = .ok vC) :
    cOn actC (g + (sl - g)) = true ∧ cArg actC (g + (sl - g)) 0 = .ok vC := by
  have hsl_eq : g + (sl - g) = sl := by omega
  rw [hsl_eq]; refine ⟨?_, hvC⟩
  unfold cOn; rw [← actOK_on ha]
  simp only [Array.getElem?_eq_getElem (by omega : sl < act.size), Option.getD_some]
  rw [← getElem!_pos act sl (by omega)]; exact hsl.2.2

private theorem symCollShuffleNode_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    {l iw ni : Nat} (hiw0 : 0 < iw) (hiw64 : iw ≤ 64) {own res : SV} {s s2 s3 s' : SS}
    (hOwn : (symArg act l 0).run s = .ok (own, s))
    (hA1 : (symArg act l 1).run s = .ok (.int iw (.node ni), s))
    {fImm : Nat → Nat} {idx64 tg : Arg} {eOut : String}
    (hfImm_ok : ∀ (iw d : Nat) (_e : SEnv) (actC : Array (Option (Array Val))) (ownC vC : Val) (u : UInt64),
      u.toNat = d → fImm d < W → cArg actC l 0 = .ok ownC → cArg actC l 1 = .ok (.int iw u) →
      cOn actC (g + fImm d) = true → cArg actC (g + fImm d) 0 = .ok vC →
      collShuffleLaneC c actC g W l = .ok { val := vC })
    (hZ : (zextTo64 iw (.node ni)).run s = .ok (idx64, s2))
    (leF : SLe s2 s3)
    (hvF : ∀ (e : SEnv), Good e s3 → (tg.val e.V 64).toNat = fImm (idx64.val e.V 64).toNat)
    (hRest : (do
      let (v, hit) ← selectActiveLane g tg (l0 :: rest) (symArg act · 0)
      oblige hit eOut
      pure v).run s3 = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  obtain ⟨p, s4, hSel, hE⟩ := sm_bind_ok hRest
  obtain ⟨u, s5, hOb, hPut⟩ := sm_bind_ok hE
  obtain ⟨rfl, rfl⟩ := sm_pure_ok hPut
  obtain ⟨leZ, hvZ⟩ := zext_toNat_u64 hiw0 hiw64 hZ
  obtain ⟨leSel, hSelOK⟩ := selectActiveLane_arg0_ok hactSz hW32 hgW hal_mem hSel
  obtain ⟨leOb, hObOK⟩ := sm_oblige_ok hOb
  refine ⟨leZ.trans (leF.trans (leSel.trans leOb)), fun e hge actC ha => ?_⟩
  obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
  obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
  have ha1_eq : a1C = .int iw (Int.u64 ((Arg.node ni).val e.V iw)) := hok1
  have hgeSel := hge.mono leOb; have hgeF := hgeSel.mono leSel; have hgeZ := hgeF.mono leF
  obtain ⟨hhit, hval⟩ := hSelOK e hgeSel actC ha
  obtain ⟨sl, hsl, htg⟩ := hhit.mp (hObOK e hge)
  obtain ⟨vC, hvC, hokv⟩ := hval sl hsl htg
  have hsl_bd := (hal_mem sl).mp hsl
  obtain ⟨honC, hvC'⟩ := cOn_cArg_of_mem hactSz ha hgW hsl_bd hvC
  have htg_eq : fImm (Int.u64 ((Arg.node ni).val e.V iw)).toNat = sl - g := by
    rw [u64_toNat hiw64, ← hvZ e hgeZ, ← hvF e hgeF, htg]
  rw [← htg_eq] at honC hvC'
  exact ⟨vC, hfImm_ok iw _ e actC ownC vC _ rfl (by omega) hownC (ha1_eq ▸ ha1C) honC hvC', hokv⟩

private theorem symCollShuffleUncond_ok {c : Coll} {act : Array (Option (Array SV))}
    {g W : Nat} {l : Nat} {own res : SV} {s s' : SS}
    (hOwn : (symArg act l 0).run s = .ok (own, s))
    {fImm : Nat → Nat} {condImm : Nat → Bool} {nodeBody : Nat → Arg → SM SV}
    {eOp eW eImm eOut : String}
    (hcondImm : ∀ d, condImm d = true → fImm d < W ∧ (act[g + fImm d]?.getD none).isSome = true)
    (hfImm_ok : ∀ (iw d : Nat) (_e : SEnv) (actC : Array (Option (Array Val))) (ownC vC : Val) (u : UInt64),
      u.toNat = d → fImm d < W → cArg actC l 0 = .ok ownC → cArg actC l 1 = .ok (.int iw u) →
      cOn actC (g + fImm d) = true → cArg actC (g + fImm d) 0 = .ok vC →
      collShuffleLaneC c actC g W l = .ok { val := vC })
    (hNode : ∀ iw ni, 0 < iw → iw ≤ 64 →
      (symArg act l 1).run s = .ok (.int iw (.node ni), s) →
      (nodeBody iw (.node ni)).run s = .ok (res, s') →
      SLe s s' ∧ ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC)
    (hRun : (do
      let .int iw ia ← symArg act l 1 | unsup eOp
      unless okW iw do unsup eW
      match ia with
      | .imm d =>
        unless d < 2 ^ iw do unsup eImm
        if condImm d then symArg act (g + fImm d) 0
        else unsup eOut
      | _ => nodeBody iw ia).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  obtain ⟨sv1, s1, hA1, hB1⟩ := sm_bind_ok hRun
  have hs1 := arg_pure_state hA1; subst hs1
  cases sv1 with
  | int iw ia =>
    dsimp only at hB1
    obtain ⟨hokw, hB1'⟩ := sm_ite_unsup_ok hB1
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw; obtain ⟨hiw0, hiw64⟩ := hokw
    cases ia with
    | imm d =>
      dsimp only at hB1'
      obtain ⟨hd_lt, hB1''⟩ := sm_ite_unsup_ok hB1'
      by_cases hin : condImm d = true
      · simp only [hin, ↓reduceIte] at hB1''
        have hsR := arg_pure_state hB1''; subst hsR
        obtain ⟨hflt, hon'⟩ := hcondImm d hin
        refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
        obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB1''
        have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
        have honC : cOn actC (g + fImm d) = true := by unfold cOn; rw [← actOK_on ha]; exact hon'
        exact ⟨vC, hfImm_ok iw d e actC ownC vC _ (u64_imm_toNat hiw64 hd_lt e.V) hflt hownC (ha1_eq ▸ ha1C) honC hvC, hokv⟩
      · simp only [Bool.eq_false_iff.mpr hin, Bool.false_eq_true, ↓reduceIte] at hB1''; exact (sm_unsup_ok hB1'').elim
    | node ni => exact hNode iw ni hiw0 hiw64 hA1 hB1'
  | _ => exact (sm_unsup_ok hB1).elim

private theorem symCollShuffleCond_ok {c : Coll} {act : Array (Option (Array SV))}
    (hactSz : act.size = SIMD)
    {g W : Nat} (hW32 : W ≤ SIMD) (hgW : g + W ≤ SIMD)
    {l0 : Nat} {rest : List Nat}
    (hal_mem : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    {l : Nat} {own res : SV} {s s' : SS}
    (hOwn : (symArg act l 0).run s = .ok (own, s))
    {inRange : Nat → Prop} [DecidablePred inRange]
    {fImm gSrc : Nat → Nat} {cmpOp : Symb.Op} {cmpRhs : Nat} {binOp : Symb.Op}
    {eOp eW eImm eOut : String}
    (hgSrc : ∀ d, gSrc d = g + fImm d)
    (hcmp_op : cmpOp ≠ .var) (hbin_op : binOp ≠ .var)
    (hcmp_spec : ∀ (idx64 : Arg) (e : SEnv) (inR : Arg),
      inR.val e.V 1 = ({ op := cmpOp, w := 1, aw := 64, a := idx64, b := .imm cmpRhs } : Node).sem 0 (fun _ => 0) e.V →
      (holds e.V inR ↔ inRange (idx64.val e.V 64).toNat))
    (hbin_spec : ∀ (idx64 tg : Arg) (e : SEnv), inRange (idx64.val e.V 64).toNat →
      tg.val e.V 64 = ({ op := binOp, w := 64, a := .imm (l - g), b := idx64 } : Node).sem 0 (fun _ => 0) e.V →
      (tg.val e.V 64).toNat = fImm (idx64.val e.V 64).toNat)
    (hfIn_ok : ∀ (iw d : Nat) (actC : Array (Option (Array Val))) (ownC vC : Val) (u : UInt64),
      u.toNat = d → inRange d → fImm d < W → cArg actC l 0 = .ok ownC → cArg actC l 1 = .ok (.int iw u) →
      cOn actC (g + fImm d) = true → cArg actC (g + fImm d) 0 = .ok vC →
      collShuffleLaneC c actC g W l = .ok { val := vC })
    (hfOut_ok : ∀ (iw d : Nat) (actC : Array (Option (Array Val))) (ownC : Val) (u : UInt64),
      u.toNat = d → ¬ inRange d → cArg actC l 0 = .ok ownC → cArg actC l 1 = .ok (.int iw u) →
      collShuffleLaneC c actC g W l = .ok { val := ownC })
    (hfImm_lt : ∀ d, inRange d → fImm d < W)
    (hRun : (do
      let .int iw ia ← symArg act l 1 | unsup eOp
      unless okW iw do unsup eW
      match ia with
      | .imm d =>
        unless d < 2 ^ iw do unsup eImm
        if inRange d then
          if (act[gSrc d]?.getD none).isSome then symArg act (gSrc d) 0
          else unsup eOut
        else pure own
      | _ =>
        let idx64 ← zextTo64 iw ia
        let inR ← cmp cmpOp 64 idx64 (.imm cmpRhs)
        let tg ← bin binOp 64 (.imm (l - g)) idx64
        let (v, hit) ← selectActiveLane g tg (l0 :: rest) (symArg act · 0)
        oblige (← liftD (·.imp inR hit)) eOut
        iteSV inR v own).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  obtain ⟨sv1, s1, hA1, hB1⟩ := sm_bind_ok hRun
  have hs1 := arg_pure_state hA1; subst hs1
  cases sv1 with
  | int iw ia =>
    dsimp only at hB1
    obtain ⟨hokw, hB1'⟩ := sm_ite_unsup_ok hB1
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw; obtain ⟨hiw0, hiw64⟩ := hokw
    cases ia with
    | imm d =>
      dsimp only at hB1'
      obtain ⟨hd_lt, hB1''⟩ := sm_ite_unsup_ok hB1'
      by_cases hin : inRange d
      · simp only [hin, ↓reduceIte, hgSrc d] at hB1''
        by_cases hon' : (act[g + fImm d]?.getD none).isSome = true
        · simp only [hon', ↓reduceIte] at hB1''
          have hsR := arg_pure_state hB1''; subst hsR
          refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
          obtain ⟨-, -, -, ownC, hownC, _⟩ := sm_arg_ok ha hOwn
          obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
          obtain ⟨-, -, -, vC, hvC, hokv⟩ := sm_arg_ok ha hB1''
          have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
          have honC : cOn actC (g + fImm d) = true := by unfold cOn; rw [← actOK_on ha]; exact hon'
          exact ⟨vC, hfIn_ok iw d actC ownC vC _ (u64_imm_toNat hiw64 hd_lt e.V) hin (hfImm_lt d hin) hownC (ha1_eq ▸ ha1C) honC hvC, hokv⟩
        · simp only [hon'] at hB1''; exact (sm_unsup_ok hB1'').elim
      · simp only [hin, ↓reduceIte] at hB1''; obtain ⟨rfl, rfl⟩ := sm_pure_ok hB1''
        refine ⟨SLe.refl _, fun e _ actC ha => ?_⟩
        obtain ⟨-, -, -, ownC, hownC, hokOwn⟩ := sm_arg_ok ha hOwn
        obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
        have ha1_eq : a1C = .int iw (Int.u64 ((Arg.imm d).val e.V iw)) := hok1
        exact ⟨ownC, hfOut_ok iw d actC ownC _ (u64_imm_toNat hiw64 hd_lt e.V) hin hownC (ha1_eq ▸ ha1C), hokOwn⟩
    | node ni =>
      dsimp only at hB1'
      obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB1'
      obtain ⟨inR, s3, hCmp, hD⟩ := sm_bind_ok hC
      obtain ⟨tg, s4, hBin, hE⟩ := sm_bind_ok hD
      obtain ⟨p, s5, hSel, hF⟩ := sm_bind_ok hE
      obtain ⟨impA, s6, hImp, hG⟩ := sm_bind_ok hF
      obtain ⟨u, s7, hOb, hIte⟩ := sm_bind_ok hG
      obtain ⟨leZ, hvZ⟩ := zext_toNat_u64 hiw0 hiw64 hZ
      obtain ⟨leC, hvC'⟩ := sm_cmp_ok hcmp_op hCmp
      obtain ⟨leA, hvA⟩ := sm_bin_ok hbin_op hBin
      obtain ⟨leSel, hSelOK⟩ := selectActiveLane_arg0_ok hactSz hW32 hgW hal_mem hSel
      obtain ⟨leImp, hImpOK⟩ := sm_imp_ok hImp
      obtain ⟨leOb, hObOK⟩ := sm_oblige_ok hOb
      have leIte : SLe s7 s' := (iteSV_ok_side (e := ⟨fun _ => { w := 1, bv := 0#1 }, fun _ => 0, fun _ => 0⟩) true hIte).1
      refine ⟨leZ.trans (leC.trans (leA.trans (leSel.trans (leImp.trans (leOb.trans leIte))))), fun e hge actC ha => ?_⟩
      obtain ⟨-, -, -, ownC, hownC, hokOwn⟩ := sm_arg_ok ha hOwn
      obtain ⟨-, -, -, a1C, ha1C, hok1⟩ := sm_arg_ok ha hA1
      have ha1_eq : a1C = .int iw (Int.u64 ((Arg.node ni).val e.V iw)) := hok1
      have hgeOb := hge.mono leIte; have hgeImp := hgeOb.mono leOb; have hgeSel := hgeImp.mono leImp
      have hgeBin := hgeSel.mono leSel; have hgeCmp := hgeBin.mono leA; have hgeZ := hgeCmp.mono leC
      have hd_eq : (Int.u64 ((Arg.node ni).val e.V iw)).toNat = (idx64.val e.V 64).toNat := by
        rw [u64_toNat hiw64, hvZ e hgeZ]
      have hinR_iff := hcmp_spec idx64 e inR (hvC' e hgeCmp)
      by_cases hin : inRange (idx64.val e.V 64).toNat
      · have htrue : holds e.V inR := hinR_iff.mpr hin
        obtain ⟨hhit, hval⟩ := hSelOK e hgeSel actC ha
        obtain ⟨sl, hsl, htg⟩ := hhit.mp ((hImpOK e hgeImp).mp (hObOK e hgeOb) htrue)
        obtain ⟨vC, hvC, hokv⟩ := hval sl hsl htg
        have hsl_bd := (hal_mem sl).mp hsl
        obtain ⟨honC, hvC'⟩ := cOn_cArg_of_mem hactSz ha hgW hsl_bd hvC
        have htg_eq : fImm (idx64.val e.V 64).toNat = sl - g := (hbin_spec idx64 tg e hin (hvA e hgeBin)).symm.trans htg
        rw [← htg_eq] at honC hvC'
        exact ⟨vC, hfIn_ok iw _ actC ownC vC _ hd_eq hin (hfImm_lt _ hin) hownC (ha1_eq ▸ ha1C) honC hvC',
          iteSV_ok_left hIte hge htrue hokv⟩
      · exact ⟨ownC, hfOut_ok iw _ actC ownC _ hd_eq hin hownC (ha1_eq ▸ ha1C),
          iteSV_ok_right hIte hge (fun h => hin (hinR_iff.mp h)) hokOwn⟩
  | _ => exact (sm_unsup_ok hB1).elim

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
    (hOwn : (symArg act l 0).run s = .ok (own, s))
    (hRes : (symCollShuffleLane c act g W (l0 :: rest) own l).run s = .ok (res, s')) :
    SLe s s' ∧
    ∀ e, Good e s' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ vC : Val, collShuffleLaneC c actC g W l = .ok { val := vC } ∧ SVOK e.V res vC := by
  have hW32' : W ≤ 32 := hW32
  have himm64 : ∀ {n : Nat} (hn : n < 2 ^ 64) (e : SEnv), ((Arg.imm n).val e.V 64).toNat = n := fun hn _ => by
    simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  cases hck : c.kind with
  | sync | mma _ | reduce _ _ | scan _ _ _ | any | all
  | ballot _ | activeMask _ | isFirst | broadcastFirst => rw [hck] at hshuf_true; cases hshuf_true
  | shuffle | broadcast =>
    unfold symCollShuffleLane at hRes; rw [hck] at hRes
    have hfImm : ∀ (iw d : Nat) (e : SEnv) (actC : Array (Option (Array Val))) (ownC vC : Val) (u : UInt64),
        u.toNat = d → d < W → cArg actC l 0 = .ok ownC → cArg actC l 1 = .ok (.int iw u) →
        cOn actC (g + d) = true → cArg actC (g + d) 0 = .ok vC →
        collShuffleLaneC c actC g W l = .ok { val := vC } := fun _ _ _ actC ownC vC u hd hdW hown ha1 hon hv => by
      unfold collShuffleLaneC; rw [hck]; dsimp only
      rw [hown, r_bind_ok, ha1, r_bind_ok]; change (Except.ok u.toNat >>= _) = _
      rw [hd, r_bind_ok, pure_bind]; exact collShuffleLaneC_nat_ok hdW hon hv
    exact symCollShuffleUncond_ok hOwn (fImm := id)
      (condImm := fun d => decide (d < W) && (act[g + d]?.getD none).isSome)
      (fun _ h => by simpa [Bool.and_eq_true, decide_eq_true_eq] using h) hfImm
      (fun iw ni hiw0 hiw64 hA1 hB => by
        obtain ⟨idx64, s2, hZ, hRest⟩ := sm_bind_ok hB
        exact symCollShuffleNode_ok hactSz hW32 hgW hal_mem hiw0 hiw64 hOwn hA1 hfImm hZ (SLe.refl _) (fun _ _ => rfl) hRest)
      hRes
  | shuffleXor =>
    unfold symCollShuffleLane at hRes; rw [hck] at hRes
    have hfImm : ∀ (iw d : Nat) (e : SEnv) (actC : Array (Option (Array Val))) (ownC vC : Val) (u : UInt64),
        u.toNat = d → (l - g) ^^^ d < W → cArg actC l 0 = .ok ownC → cArg actC l 1 = .ok (.int iw u) →
        cOn actC (g + ((l - g) ^^^ d)) = true → cArg actC (g + ((l - g) ^^^ d)) 0 = .ok vC →
        collShuffleLaneC c actC g W l = .ok { val := vC } := fun _ _ _ actC ownC vC u hd hdW hown ha1 hon hv => by
      unfold collShuffleLaneC; rw [hck]; dsimp only
      rw [hown, r_bind_ok, ha1, r_bind_ok]; change (Except.ok u.toNat >>= _) = _
      rw [hd, r_bind_ok, pure_bind]; exact collShuffleLaneC_nat_ok hdW hon hv
    exact symCollShuffleUncond_ok hOwn (fImm := fun d => (l - g) ^^^ d)
      (condImm := fun d => decide ((l - g) ^^^ d < W) && (act[g + ((l - g) ^^^ d)]?.getD none).isSome)
      (fun _ h => by simpa [Bool.and_eq_true, decide_eq_true_eq] using h) hfImm
      (fun iw ni hiw0 hiw64 hA1 hB => by
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB; obtain ⟨tg, s3, hXor, hRest⟩ := sm_bind_ok hC
        obtain ⟨leF, hvF⟩ := sm_bin_ok (by simp) hXor
        exact symCollShuffleNode_ok hactSz hW32 hgW hal_mem hiw0 hiw64 hOwn hA1 hfImm hZ leF
          (fun e hg => by rw [hvF e hg, Node.sem, BitVec.toNat_xor, himm64 (n := l - g) (by omega)]) hRest)
      hRes
  | rotateDown =>
    unfold symCollShuffleLane at hRes; rw [hck] at hRes
    have hfImm : ∀ (iw d : Nat) (e : SEnv) (actC : Array (Option (Array Val))) (ownC vC : Val) (u : UInt64),
        u.toNat = d → (l - g + d) % W < W → cArg actC l 0 = .ok ownC → cArg actC l 1 = .ok (.int iw u) →
        cOn actC (g + (l - g + d) % W) = true → cArg actC (g + (l - g + d) % W) 0 = .ok vC →
        collShuffleLaneC c actC g W l = .ok { val := vC } := fun _ _ _ actC ownC vC u hd hdW hown ha1 hon hv => by
      unfold collShuffleLaneC; rw [hck]; dsimp only
      rw [hown, r_bind_ok, ha1, r_bind_ok]; change (Except.ok u.toNat >>= _) = _
      rw [hd, r_bind_ok, pure_bind]; exact collShuffleLaneC_nat_ok hdW hon hv
    exact symCollShuffleUncond_ok hOwn (fImm := fun d => (l - g + d) % W)
      (condImm := fun d => (act[g + (l - g + d) % W]?.getD none).isSome)
      (fun _ h => ⟨Nat.mod_lt _ hW0, h⟩) hfImm
      (fun iw ni hiw0 hiw64 hA1 hB => by
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB; obtain ⟨rem, s3, hRem, hD⟩ := sm_bind_ok hC
        obtain ⟨sum, s4, hSum, hE⟩ := sm_bind_ok hD; obtain ⟨tg, s5, hTg, hRest⟩ := sm_bind_ok hE
        obtain ⟨leR, hvR⟩ := sm_bin_ok (by simp) hRem; obtain ⟨leS, hvS⟩ := sm_bin_ok (by simp) hSum
        obtain ⟨leT, hvT⟩ := sm_bin_ok (by simp) hTg
        exact symCollShuffleNode_ok hactSz hW32 hgW hal_mem hiw0 hiw64 hOwn hA1 hfImm hZ (leR.trans (leS.trans leT))
          (fun e hg => by
            have hlt1 : (idx64.val e.V 64).toNat % W < W := Nat.mod_lt _ hW0
            have hrem : (rem.val e.V 64).toNat = (idx64.val e.V 64).toNat % W := by
              rw [hvR e (hg.mono (leS.trans leT))]; dsimp only [Node.sem]
              change ((idx64.val e.V 64) % ((Arg.imm W).val e.V 64)).toNat = _; rw [BitVec.toNat_umod, himm64 (n := W) (by omega)]
            have hsum : (sum.val e.V 64).toNat = (l - g) + (idx64.val e.V 64).toNat % W := by
              rw [hvS e (hg.mono leT)]; dsimp only [Node.sem]
              rw [BitVec.toNat_add, hrem, himm64 (n := l - g) (by omega)]; exact Nat.mod_eq_of_lt (by omega)
            rw [hvT e hg]; dsimp only [Node.sem]
            change ((sum.val e.V 64) % ((Arg.imm W).val e.V 64)).toNat = _
            rw [BitVec.toNat_umod, himm64 (n := W) (by omega), hsum, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) hRest)
      hRes
  | rotateUp =>
    unfold symCollShuffleLane at hRes; rw [hck] at hRes
    have hfImm : ∀ (iw d : Nat) (e : SEnv) (actC : Array (Option (Array Val))) (ownC vC : Val) (u : UInt64),
        u.toNat = d → (l - g + W - d % W) % W < W → cArg actC l 0 = .ok ownC → cArg actC l 1 = .ok (.int iw u) →
        cOn actC (g + (l - g + W - d % W) % W) = true → cArg actC (g + (l - g + W - d % W) % W) 0 = .ok vC →
        collShuffleLaneC c actC g W l = .ok { val := vC } := fun _ _ _ actC ownC vC u hd hdW hown ha1 hon hv => by
      unfold collShuffleLaneC; rw [hck]; dsimp only
      rw [hown, r_bind_ok, ha1, r_bind_ok]; change (Except.ok u.toNat >>= _) = _
      rw [hd, r_bind_ok, pure_bind]; exact collShuffleLaneC_nat_ok hdW hon hv
    exact symCollShuffleUncond_ok hOwn (fImm := fun d => (l - g + W - d % W) % W)
      (condImm := fun d => (act[g + (l - g + W - d % W) % W]?.getD none).isSome)
      (fun _ h => ⟨Nat.mod_lt _ hW0, h⟩) hfImm
      (fun iw ni hiw0 hiw64 hA1 hB => by
        obtain ⟨idx64, s2, hZ, hC⟩ := sm_bind_ok hB; obtain ⟨rem, s3, hRem, hD⟩ := sm_bind_ok hC
        obtain ⟨diff, s4, hDiff, hE⟩ := sm_bind_ok hD; obtain ⟨tg, s5, hTg, hRest⟩ := sm_bind_ok hE
        obtain ⟨leR, hvR⟩ := sm_bin_ok (by simp) hRem; obtain ⟨leD, hvD⟩ := sm_bin_ok (by simp) hDiff
        obtain ⟨leT, hvT⟩ := sm_bin_ok (by simp) hTg
        exact symCollShuffleNode_ok hactSz hW32 hgW hal_mem hiw0 hiw64 hOwn hA1 hfImm hZ (leR.trans (leD.trans leT))
          (fun e hg => by
            have hlt1 : (idx64.val e.V 64).toNat % W < W := Nat.mod_lt _ hW0
            have hrem : (rem.val e.V 64).toNat = (idx64.val e.V 64).toNat % W := by
              rw [hvR e (hg.mono (leD.trans leT))]; dsimp only [Node.sem]
              change ((idx64.val e.V 64) % ((Arg.imm W).val e.V 64)).toNat = _; rw [BitVec.toNat_umod, himm64 (n := W) (by omega)]
            have hdiff : (diff.val e.V 64).toNat = l - g + W - (idx64.val e.V 64).toNat % W := by
              rw [hvD e (hg.mono leT)]; dsimp only [Node.sem]
              rw [BitVec.toNat_sub, hrem, himm64 (n := l - g + W) (by omega),
                show 2 ^ 64 - (idx64.val e.V 64).toNat % W + (l - g + W) = 2 ^ 64 + (l - g + W - (idx64.val e.V 64).toNat % W) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hvT e hg]; dsimp only [Node.sem]
            change ((diff.val e.V 64) % ((Arg.imm W).val e.V 64)).toNat = _
            rw [BitVec.toNat_umod, himm64 (n := W) (by omega), hdiff]) hRest)
      hRes
  | shuffleDown =>
    unfold symCollShuffleLane at hRes; rw [hck] at hRes
    exact symCollShuffleCond_ok hactSz hW32 hgW hal_mem hOwn
      (inRange := fun d => l - g + d < W) (fImm := fun d => l - g + d) (gSrc := fun d => g + (l - g) + d)
      (cmpOp := .ult) (cmpRhs := W - (l - g)) (binOp := .add)
      (fun d => Nat.add_assoc g (l - g) d) (by simp) (by simp)
      (fun idx64 e inR hval => by
        simp only [holds, hval, Node.sem, BitVec.ult, himm64 (n := W - (l - g)) (by omega)]
        cases hdec : decide ((idx64.val e.V 64).toNat < W - (l - g))
        · change false = true ↔ _; simp only [Bool.false_eq_true, false_iff]
          have hlt := of_decide_eq_false hdec; omega
        · change true = true ↔ _; simp only [true_iff]
          have hlt := of_decide_eq_true hdec; omega)
      (fun idx64 tg e hin hval => by
        rw [hval, Node.sem]; dsimp only; rw [BitVec.toNat_add, himm64 (n := l - g) (by omega)]; exact Nat.mod_eq_of_lt (by omega))
      (fun _ d actC ownC vC u hd hin hdW hown ha1 hon hv => by
        unfold collShuffleLaneC; rw [hck]; dsimp only
        rw [hown, r_bind_ok, ha1, r_bind_ok]; change (Except.ok u.toNat >>= _) = _
        rw [hd, r_bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hin), pure_bind]; exact collShuffleLaneC_nat_ok hdW hon hv)
      (fun _ d actC ownC u hd hout hown ha1 => by
        unfold collShuffleLaneC; rw [hck]; dsimp only
        rw [hown, r_bind_ok, ha1, r_bind_ok]; change (Except.ok u.toNat >>= _) = _
        rw [hd, r_bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hout)]; rfl)
      (fun _ h => h) hRes
  | shuffleUp =>
    unfold symCollShuffleLane at hRes; rw [hck] at hRes
    exact symCollShuffleCond_ok hactSz hW32 hgW hal_mem hOwn
      (inRange := fun d => d ≤ l - g) (fImm := fun d => l - g - d) (gSrc := fun d => g + (l - g - d))
      (cmpOp := .ule) (cmpRhs := l - g) (binOp := .sub)
      (fun _ => rfl) (by simp) (by simp)
      (fun idx64 e inR hval => by
        simp only [holds, hval, Node.sem, BitVec.ule, himm64 (n := l - g) (by omega)]
        cases hdec : decide ((idx64.val e.V 64).toNat ≤ l - g)
        · change false = true ↔ _; simp only [Bool.false_eq_true, false_iff]
          exact of_decide_eq_false hdec
        · change true = true ↔ _; simp only [true_iff]
          exact of_decide_eq_true hdec)
      (fun idx64 tg e hin hval => by
        rw [hval, Node.sem]; dsimp only; rw [BitVec.toNat_sub, himm64 (n := l - g) (by omega)]
        have hlt := (idx64.val e.V 64).isLt
        rw [show 2 ^ 64 - (idx64.val e.V 64).toNat + (l - g) = (l - g - (idx64.val e.V 64).toNat) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      (fun _ d actC ownC vC u hd hin hdW hown ha1 hon hv => by
        unfold collShuffleLaneC; rw [hck]; dsimp only
        rw [hown, r_bind_ok, ha1, r_bind_ok]; change (Except.ok u.toNat >>= _) = _
        rw [hd, r_bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hin), pure_bind]; exact collShuffleLaneC_nat_ok hdW hon hv)
      (fun _ d actC ownC u hd hout hown ha1 => by
        unfold collShuffleLaneC; rw [hck]; dsimp only
        rw [hown, r_bind_ok, ha1, r_bind_ok]; change (Except.ok u.toNat >>= _) = _
        rw [hd, r_bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hout)]; rfl)
      (fun _ _ => by omega) hRes
  | fillUp _ | fillDown _ => exact symCollFillLane_ok hactSz hW32 hgW hl_lt hOwn (by rw [hck]) hRes

/-! ## Subgroup operations & `symCombine_ok` -/

private theorem symCollXsBuild_ok {act : Array (Option (Array SV))} {g W : Nat}
    {xs : List (Option SV)} {ss s1 : SS}
    (hm : ((List.range W).mapM fun j =>
      if (act[g + j]?.getD none).isSome then some <$> symArg act (g + j) 0 else pure none).run ss = .ok (xs, s1)) :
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
      · simp only [honj, ↓reduceIte, Functor.map] at hstep
        unfold StateT.map StateT.run at hstep
        simp only [bind, Except.bind, pure, Except.pure] at hstep
        cases harg : symArg act (g + j) 0 s0 with
        | error _ => rw [harg] at hstep; cases hstep
        | ok p =>
          rw [harg] at hstep; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hstep)
          have harg' : (symArg act (g + j) 0).run s0 = .ok p := harg
          refine ⟨by rw [arg_pure_state harg']; exact SLe.refl _, fun e actC ha => ?_⟩
          obtain ⟨-, -, -, vc, hvc, hokv⟩ := sm_arg_ok ha harg'
          have honC : cOn actC (g + j) = true := by unfold cOn; rw [← actOK_on ha]; exact honj
          exact ⟨some vc, by dsimp only [fC]; simp only [honC, ↓reduceIte, Functor.map, Except.map, hvc], hokv⟩
      · have honf := Bool.eq_false_iff.mpr honj
        simp only [honf, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hstep
        refine ⟨SLe.refl _, fun e actC ha => ?_⟩
        have honC : cOn actC (g + j) = false := by unfold cOn; rw [← actOK_on ha]; exact honf
        exact ⟨none, by dsimp only [fC]; simp only [honC, Bool.false_eq_true, ↓reduceIte]; rfl, trivial⟩)
  have hxLen' : xs.length = W := by simpa using hxLen
  refine ⟨le1, hxLen', fun e actC ha => ?_⟩
  obtain ⟨lC, hlC, hlCLen, hrest⟩ := ProofUtil.list_mapM_range_except_ok (n := W)
    (f := fC actC) (P := fun j rc => OptSVOK e.V xs.toArray[j]! rc)
    (fun j hj => by
      obtain ⟨rc, hrc, hokc⟩ := hxMap j (by omega) (by simp; exact hj) e actC ha
      simp only [List.getElem_range] at hrc hokc
      rw [getElem!_pos xs.toArray j (by simp [hxLen']; exact hj), List.getElem_toArray]
      exact ⟨rc, hrc, hokc⟩)
  refine ⟨lC.toArray, by rw [Array.mapM_eq_mapM_toList, Array.toList_range, hlC]; rfl, by simp [hlCLen], fun j hj => ?_⟩
  simpa [getElem!_pos lC.toArray j (by simp [hlCLen]; exact hj)] using hrest j (by omega)

private theorem symArg_truthy_bind_ok {α : Type} {act : Array (Option (Array SV))} {l : Nat} {e1 e2 : String}
    {k : Arg → SM α} {res : α} {s s' : SS}
    (h : (do
      let .int w x ← symArg act l 0 | unsup e1
      unless okW w do unsup e2
      let b ← not1 (← eqN w x (.imm 0))
      k b).run s = .ok (res, s')) :
    ∃ bA s1, SLe s s1 ∧ (k bA).run s1 = .ok (res, s') ∧
      ∀ e, Good e s1 → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        ∃ bC : Bool, (cArg actC l 0 >>= truthy) = .ok bC ∧ (holds e.V bA ↔ bC = true) := by
  obtain ⟨sv, sA, hA, hB⟩ := sm_bind_ok h
  have hsA := arg_pure_state hA; subst sA
  cases sv with
  | int w x =>
    dsimp only at hB
    obtain ⟨hokw, hB'⟩ := sm_ite_unsup_ok hB
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw; obtain ⟨_, hw64⟩ := hokw
    obtain ⟨eq0, sB, hEq, hC⟩ := sm_bind_ok hB'
    obtain ⟨bA, s1, hNot, hK⟩ := sm_bind_ok hC
    obtain ⟨leEq, hvEq⟩ := sm_eq_ok hEq; obtain ⟨leNot, hvNot⟩ := sm_not1_ok hNot
    refine ⟨bA, s1, leEq.trans leNot, hK, fun e hge actC ha => ?_⟩
    obtain ⟨-, -, -, vc, hvc, hokv⟩ := sm_arg_ok ha hA
    have hvc_eq : vc = .int w (Int.u64 (x.val e.V w)) := hokv
    refine ⟨Int.u64 (x.val e.V w) != 0, by rw [hvc, hvc_eq, r_bind_ok]; rfl, ?_⟩
    rw [hvNot e hge, hvEq e (hge.mono leNot)]
    have h0 : ((Arg.imm 0).val e.V w) = 0#w := rfl; rw [h0]
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro hne he; apply hne; apply BitVec.eq_of_toNat_eq
      have := congrArg UInt64.toNat he; rwa [u64_toNat hw64] at this
    · intro hne he; rw [he] at hne; exact hne (UInt64.toNat_inj.mp (by rw [u64_toNat hw64]; rfl))
  | _ => exact (sm_unsup_ok hB).elim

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
    (fun done l _ acc s acc1 s' _ hinv hst => by
      obtain ⟨bA, sC, leAB, hD, hTrOK⟩ := symArg_truthy_bind_ok hst
      have hcomb : SLe sC s' ∧ ∀ e, Good e s' →
          (holds e.V acc1 ↔ if isAll = true then holds e.V acc ∧ holds e.V bA else holds e.V acc ∨ holds e.V bA) := by
        cases isAll with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hD ⊢; exact sm_or1_ok hD
        | true => simp only [↓reduceIte] at hD ⊢; exact sm_and1_ok hD
      obtain ⟨leC, hvComb⟩ := hcomb
      refine ⟨leAB.trans leC, fun e hge actC ha => ?_⟩
      obtain ⟨bC, hbC, hbIff⟩ := hTrOK e (hge.mono leC) actC ha
      obtain ⟨rC, hrC, hrIff⟩ := hinv e (hge.mono (leAB.trans leC)) actC ha
      refine ⟨if isAll = true then rC && bC else rC || bC, ?_, ?_⟩
      · rw [List.foldlM_append, hrC, r_bind_ok, List.foldlM_cons]
        have hstep : (cArg actC l 0 >>= truthy) >>= (fun b => pure (if isAll = true then rC && b else rC || b)) =
            Except.ok (if isAll = true then rC && bC else rC || bC) := by rw [hbC]; rfl
        simpa only [bind_assoc, List.foldlM_nil, bind_pure] using hstep
      · rw [hvComb e hge, hrIff, hbIff]; cases isAll <;> simp)
    lanes [] _ ss r ss' rfl
    (fun _ _ _ _ => ⟨isAll, rfl, by cases isAll <;> simp [holds, Arg.val]⟩) h1
  simpa only [List.nil_append] using hfold

private theorem symCollSubgroup_bitmask_loop_ok {act : Array (Option (Array SV))}
    {g W w : Nat} (isActive : Bool) (hW32 : W ≤ SIMD) (hw64 : w ≤ 64)
    {lanes : List Nat} (hl_sub : ∀ l ∈ lanes, g ≤ l ∧ l < g + W)
    {bits : Arg} {ss ss' : SS}
    (h1 : (lanes.foldlM (m := SM) (fun acc l =>
      if isActive = true then
        bin .or w acc (.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))
      else do
        let .int aw x ← symArg act l 0 | unsup "SIMD ballot operand"
        unless okW aw do unsup "SIMD ballot operand width"
        let b ← not1 (← eqN aw x (.imm 0))
        let withBit ← bin .or w acc (.imm (((1 : Nat) <<< (l - g)) % 2 ^ w))
        ite w b withBit acc) (Arg.imm 0)).run ss = .ok (bits, ss')) :
    SLe ss ss' ∧
    ∀ (e : SEnv), Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ bC : UInt64,
        (lanes.foldlM (m := R) (fun (b : UInt64) l => do
          let onBit ← if isActive = true then pure true else truthy (← cArg actC l 0)
          if onBit then pure (b ||| ((1 : UInt64) <<< (l - g).toUInt64))
          else pure b) (0 : UInt64)) = Except.ok bC ∧
        Int.u64 (bits.val e.V w) = bC &&& mask w := by
  have hW32' : W ≤ 32 := hW32
  have hor_step : ∀ (e : SEnv) (acc wb : Arg) (bC : UInt64) (l : Nat),
      l - g < 32 → Int.u64 (acc.val e.V w) = bC &&& mask w →
      wb.val e.V w = ({ op := .or, w, a := acc, b := .imm (((1 : Nat) <<< (l - g)) % 2 ^ w) } : Node).sem 0 (fun _ => 0) e.V →
      Int.u64 (wb.val e.V w) = (bC ||| ((1 : UInt64) <<< (l - g).toUInt64)) &&& mask w := by
    intro e acc wb bC l hl_bd hbEq hwb
    have hbit_eq : ((((1 : UInt64) <<< (l - g).toUInt64) &&& mask w)).toNat = ((1 : Nat) <<< (l - g)) % 2 ^ w := by
      rw [Sem.toNat_and_mask _ _ hw64, UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : l - g < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : l - g < 64), Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
    have hdist : (bC ||| ((1 : UInt64) <<< (l - g).toUInt64)) &&& mask w =
        (bC &&& mask w) ||| (((1 : UInt64) <<< (l - g).toUInt64) &&& mask w) :=
      UInt64.toNat_inj.mp (by
        simp only [UInt64.toNat_and, UInt64.toNat_or]
        exact Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_right])
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hwb, Node.sem, BitVec.toNat_or, hdist, UInt64.toNat_or, ← u64_toNat hw64, hbEq, hbit_eq]
    simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_mod]
  have hfold := sm_foldlM_ok lanes
    (fun done (acc : Arg) s => ∀ (e : SEnv), Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ bC : UInt64,
        (done.foldlM (m := R) (fun (b : UInt64) l => do
          let onBit ← if isActive = true then pure true else truthy (← cArg actC l 0)
          if onBit then pure (b ||| ((1 : UInt64) <<< (l - g).toUInt64))
          else pure b) (0 : UInt64)) = Except.ok bC ∧
        Int.u64 (acc.val e.V w) = bC &&& mask w)
    (fun done l _ acc s acc1 s' hdone hinv hst => by
      have hl_bd : l - g < 32 := by have := hl_sub l (hdone ▸ List.mem_append_right _ (.head _)); omega
      cases isActive with
      | true =>
        simp only [↓reduceIte] at hst
        obtain ⟨hle, hv⟩ := sm_bin_ok (by simp) hst
        refine ⟨hle, fun e hge actC ha => ?_⟩
        obtain ⟨bC, hbC, hbEq⟩ := hinv e (hge.mono hle) actC ha
        refine ⟨bC ||| ((1 : UInt64) <<< (l - g).toUInt64), ?_, hor_step e acc acc1 bC l hl_bd hbEq (hv e hge)⟩
        rw [List.foldlM_append, hbC, r_bind_ok, List.foldlM_cons]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hst
        obtain ⟨bA, sC, leTr, hD, hTrOK⟩ := symArg_truthy_bind_ok hst
        obtain ⟨wb, sD, hOr, hIte⟩ := sm_bind_ok hD
        obtain ⟨leOr, hvOr⟩ := sm_bin_ok (by simp) hOr
        obtain ⟨leIte, hvIte⟩ := sm_ite_ok hIte
        refine ⟨leTr.trans (leOr.trans leIte), fun e hge actC ha => ?_⟩
        obtain ⟨onBit, honBit, hnz⟩ := hTrOK e (hge.mono (leOr.trans leIte)) actC ha
        obtain ⟨bC, hbC, hbEq⟩ := hinv e (hge.mono (leTr.trans (leOr.trans leIte))) actC ha
        have hstepC : (done ++ [l]).foldlM (m := R) (fun (b : UInt64) l => do
            let onBit ← if false = true then pure true else truthy (← cArg actC l 0)
            if onBit then pure (b ||| ((1 : UInt64) <<< (l - g).toUInt64)) else pure b) (0 : UInt64) =
          .ok (if onBit then bC ||| ((1 : UInt64) <<< (l - g).toUInt64) else bC) := by
          rw [List.foldlM_append, hbC, r_bind_ok, List.foldlM_cons]
          have h1' : ((cArg actC l 0 >>= truthy) >>= fun ob =>
              (if ob = true then pure (bC ||| ((1 : UInt64) <<< (l - g).toUInt64)) else pure bC) >>=
                fun x => pure x) = .ok (if onBit then bC ||| ((1 : UInt64) <<< (l - g).toUInt64) else bC) := by
            rw [honBit, r_bind_ok]; cases onBit <;> rfl
          simpa only [Bool.false_eq_true, ↓reduceIte, bind_assoc, List.foldlM_nil] using h1'
        refine ⟨if onBit then bC ||| ((1 : UInt64) <<< (l - g).toUInt64) else bC, hstepC, ?_⟩
        rw [hvIte e hge]
        cases hon : onBit with
        | true =>
          have hba : (bA.val e.V 1).getLsbD 0 = true := hnz.mpr hon
          rw [hba, Bool.cond_true]; exact hor_step e acc wb bC l hl_bd hbEq (hvOr e (hge.mono leIte))
        | false =>
          have hba : (bA.val e.V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by have := hnz.mp h; rw [hon] at this; cases this
          rw [hba, Bool.cond_false]; exact hbEq)
    lanes [] (.imm 0) ss bits ss' rfl
    (fun _ _ _ _ => ⟨0, rfl, UInt64.toNat_inj.mp (by rw [u64_toNat hw64]; simp [Arg.val])⟩) h1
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
    (fun done l _ acc s acc1 s' hdone ⟨haccSz, hprev⟩ hst => by
      unfold symCollShuffleStep at hst
      have hl_bd := (hal_mem l).mp (hdone ▸ List.mem_append_right _ (.head _))
      obtain ⟨own, sA, hOwn, hB⟩ := sm_bind_ok hst; have hsA := arg_pure_state hOwn; subst sA
      obtain ⟨res, sR, hRes, hPut⟩ := sm_bind_ok hB; obtain ⟨rfl, rfl⟩ := sm_pure_ok hPut
      obtain ⟨leR, hLaneOK⟩ := symCollShuffleLane_ok hactSz hW0 hW32 hgW hal_mem hshuf_true (by omega) (by omega) hOwn hRes
      refine ⟨leR, by simp [haccSz], fun e hge actC ha outsC hoCSz => ?_⟩
      obtain ⟨oC1, hoC1, hoC1Sz, hoC1OK⟩ := hprev e (hge.mono leR) actC ha outsC hoCSz
      obtain ⟨vC, hvC, hokv⟩ := hLaneOK e hge actC ha
      refine ⟨oC1.set! l { val := vC }, ?_, by simp [hoC1Sz], fun lx hlx => ?_⟩
      · rw [List.foldlM_append, hoC1, r_bind_ok, List.foldlM_cons, hvC, r_bind_ok, pure_bind]; rfl
      · by_cases hlxl : lx = l
        · subst hlxl
          simp only [List.mem_append_right _ (.head _), ↓reduceIte,
            ProofUtil.array_getElem!_set!_self (by omega : lx < acc.size),
            ProofUtil.array_getElem!_set!_self (by omega : lx < oC1.size)]
          exact ⟨trivial, trivial, hokv⟩
        · rw [ProofUtil.array_getElem!_set!_ne _ hlxl, ProofUtil.array_getElem!_set!_ne _ hlxl]
          have hprev_lx := hoC1OK lx hlx
          have hin_iff : (lx ∈ done ++ [l]) ↔ lx ∈ done := by simp [hlxl]
          by_cases hdin : lx ∈ done <;> simp_all)
    (l0 :: rest) [] outs ss outs' ss' rfl
    ⟨hoSz, fun _ _ _ _ outsC hoCSz => ⟨outsC, rfl, hoCSz, fun _ _ => by simp⟩⟩ hfold_shuf
  simpa only [List.nil_append] using hfold

private theorem symCollSubgroup_foldl_set!_ok {P : Prop} {act : Array (Option (Array SV))}
    {g W : Nat} (hgW : g + W ≤ SIMD) {lanes : List Nat}
    (hal_mem : ∀ l, l ∈ lanes ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true)
    {e : SEnv} {outs : Array SV} {outsC : Array Out} (hoSz : outs.size = SIMD) (hoCSz : outsC.size = SIMD)
    {fS : Nat → SV} {fC : Nat → Out}
    (hLane : ∀ l ∈ lanes, (fC l).inactive = false ∧ (fC l).approx = false ∧ SVOK e.V (fS l) (fC l).val) :
    ∀ l < SIMD,
      if g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true then
        (P ∧ (lanes.foldl (fun o l => o.set! l (fS l)) outs)[l]! = outs[l]! ∧
          (lanes.foldl (fun o l => o.set! l (fC l)) outsC)[l]! = outsC[l]!) ∨
        ((lanes.foldl (fun o l => o.set! l (fC l)) outsC)[l]!.inactive = false ∧
          (lanes.foldl (fun o l => o.set! l (fC l)) outsC)[l]!.approx = false ∧
          SVOK e.V (lanes.foldl (fun o l => o.set! l (fS l)) outs)[l]!
            (lanes.foldl (fun o l => o.set! l (fC l)) outsC)[l]!.val)
      else (lanes.foldl (fun o l => o.set! l (fS l)) outs)[l]! = outs[l]! ∧
        (lanes.foldl (fun o l => o.set! l (fC l)) outsC)[l]! = outsC[l]! := by
  have hal_lt : ∀ x ∈ lanes, x < SIMD := fun x hx => by have := (hal_mem x).mp hx; omega
  intro l hl
  rw [foldl_set!_get! _ _ outs (fun x hx => by rw [hoSz]; exact hal_lt x hx) l (by omega),
    foldl_set!_get! _ _ outsC (fun x hx => by rw [hoCSz]; exact hal_lt x hx) l (by omega)]
  by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
  · have hmem : l ∈ lanes := (hal_mem l).mpr hcond
    simp only [hcond, hmem, ↓reduceIte]; exact .inr (hLane l hmem)
  · have hnot : l ∉ lanes := fun hm => hcond ((hal_mem l).mp hm)
    simp [hcond, hnot]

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
  unfold symCollSubgroup at h; dsimp only at h
  let alanes := (List.range' g W).filter fun l => (act[l]?.getD none).isSome
  have hal_mem : ∀ l, l ∈ alanes ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true := fun l => by
    simp only [alanes, List.mem_filter, mem_range'_iff, and_assoc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
    · simpa only [Array.getElem?_eq_getElem (by omega : l < act.size), Option.getD_some, getElem!_pos act l (by omega)] using h3
    · simpa only [Array.getElem?_eq_getElem (by omega : l < act.size), Option.getD_some, getElem!_pos act l (by omega)] using h3
  have hal_eq_on : ∀ (e : SEnv) (actC : Array (Option (Array Val))), ActOK e.V act actC →
      (List.range' g W).filter (cOn actC) = alanes :=
    fun _ _ ha => List.filter_congr fun l _ => (actOK_on ha l).symm
  cases hal : (List.range' g W).filter (fun l => (act[l]?.getD none).isSome) with
  | nil =>
    rw [hal] at h; dsimp only at h; change alanes = [] at hal
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    refine ⟨SLe.refl _, hoSz, fun e _ actC ha outsC hoCSz =>
      ⟨outsC, by unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal]; rfl, hoCSz, fun l _ => ?_⟩⟩
    have hnot : ¬ (g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true) := fun hc => by have := (hal_mem l).mpr hc; rw [hal] at this; cases this
    simp [hnot]
  | cons l0 rest =>
    rw [hal] at h; dsimp only at h; change alanes = l0 :: rest at hal
    have hal_mem' : ∀ l, l ∈ l0 :: rest ↔ g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true := fun l => hal ▸ hal_mem l
    cases hck : c.kind with
    | sync =>
      rw [hck] at h; dsimp only at h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      refine ⟨SLe.refl _, hoSz, fun e _ actC ha outsC hoCSz =>
        ⟨outsC, by unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; rfl, hoCSz, fun _ _ => ?_⟩⟩
      split
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | mma _ => rw [hck] at h; exact (sm_unsup_ok h).elim
    | reduce op s | scan op s incl =>
      rw [hck] at h; dsimp only at h
      obtain ⟨xs, s1, h1, h2⟩ := sm_bind_ok h; obtain ⟨rs, s2, h3, h4⟩ := sm_bind_ok h2
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
      obtain ⟨le1, hxLen, hxsC⟩ := symCollXsBuild_ok h1
      obtain ⟨le2, _, hrsOK⟩ := symReduceGroup_ok (by obtain ⟨m, hm⟩ := hpowW; exact ⟨m, by simp [hxLen, hm]⟩) h3
      refine ⟨le1.trans le2, by rw [foldl_set!_size, hoSz], fun e hge actC ha outsC hoCSz => ?_⟩
      obtain ⟨xsC, hmapC, hxsCSz, hxsCOK⟩ := hxsC e actC ha
      obtain ⟨rsC, hredC, _, hrsCOK⟩ := hrsOK e hge xsC (by simp [hxLen, hxsCSz]) (fun j hj => hxsCOK j (by simpa [hxLen] using hj))
      refine ⟨(l0 :: rest).foldl (fun o l => o.set! l rsC[l - g]!) outsC, ?_, by rw [foldl_set!_size, hoCSz],
        symCollSubgroup_foldl_set!_ok (fS := fun l => rs[l - g]!) (fC := fun l => rsC[l - g]!) hgW hal_mem' hoSz hoCSz fun l hl => ?_⟩
      · unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; dsimp only
        rw [bind_assoc, hmapC, r_bind_ok, hredC]; rfl
      · have := (hal_mem' l).mp hl; have hok := hrsCOK (l - g) (by simp [hxLen]; omega)
        exact ⟨hok.2.1, hok.2.2, hok.1⟩
    | any | all =>
      rw [hck] at h; dsimp only at h
      obtain ⟨r, s1, h1, h2⟩ := sm_bind_ok h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      obtain ⟨le1, hres⟩ := symCollSubgroup_anyAll_loop_ok (isAll := c.kind == .all) (by rw [hck]; exact h1)
      refine ⟨le1, by rw [foldl_set!_size, hoSz], fun e hge actC ha outsC hoCSz => ?_⟩
      obtain ⟨rC, hrC, hrIff⟩ := hres e hge actC ha
      refine ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := .int 1 (if rC then 1 else 0) }) outsC, ?_,
        by rw [foldl_set!_size, hoCSz],
        symCollSubgroup_foldl_set!_ok (fS := fun _ => .int 1 r)
          (fC := fun _ => { val := .int 1 (if rC then 1 else 0) }) hgW hal_mem' hoSz hoCSz fun _ _ => ?_⟩
      · unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; dsimp only
        rw [hck] at hrC; rw [hrC]; rfl
      · refine ⟨rfl, rfl, ?_⟩
        show Val.int 1 (if rC then 1 else 0) = Val.int 1 (Int.u64 (r.val e.V 1))
        congr 1; apply UInt64.toNat_inj.mp; rw [u64_toNat (by omega)]
        have hlt := (r.val e.V 1).isLt
        cases hrC' : rC with
        | true =>
          have hh : (r.val e.V 1).getLsbD 0 = true := hrIff.mpr hrC'
          simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq] at hh; change 1 = (r.val e.V 1).toNat; omega
        | false =>
          have hh : ¬ (r.val e.V 1).getLsbD 0 = true := fun h => by have := hrIff.mp h; rw [hrC'] at this; cases this
          simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq] at hh; change 0 = (r.val e.V 1).toNat; omega
    | activeMask w | ballot w =>
      rw [hck] at h; dsimp only at h
      obtain ⟨hokw, h'⟩ := sm_ite_unsup_ok h
      simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw; obtain ⟨_, hw64⟩ := hokw
      obtain ⟨bits, s1, h1, h2⟩ := sm_bind_ok h'; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      obtain ⟨le1, hres⟩ := symCollSubgroup_bitmask_loop_ok (c.kind == .activeMask w) hW32 hw64
        (fun l hl => by have := (hal_mem' l).mp hl; exact ⟨this.1, this.2.1⟩) (by rw [hck]; exact h1)
      refine ⟨le1, by rw [foldl_set!_size, hoSz], fun e hge actC ha outsC hoCSz => ?_⟩
      obtain ⟨bC, hbC, hbEq⟩ := hres e hge actC ha
      refine ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := .int w (bC &&& mask w) }) outsC, ?_,
        by rw [foldl_set!_size, hoCSz],
        symCollSubgroup_foldl_set!_ok (fS := fun _ => .int w bits)
          (fC := fun _ => { val := .int w (bC &&& mask w) }) hgW hal_mem' hoSz hoCSz fun _ _ =>
          ⟨rfl, rfl, congrArg (Val.int w) hbEq.symm⟩⟩
      unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; dsimp only
      rw [hck] at hbC; rw [hbC]; rfl
    | isFirst =>
      rw [hck] at h; dsimp only at h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      exact ⟨SLe.refl _, by rw [foldl_set!_size, hoSz], fun e _ actC ha outsC hoCSz =>
        ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := .int 1 (if l == l0 then 1 else 0) }) outsC,
          by unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; rfl,
          by rw [foldl_set!_size, hoCSz],
          symCollSubgroup_foldl_set!_ok (fS := fun l => .int 1 (.imm (if l == l0 then 1 else 0)))
            (fC := fun l => { val := .int 1 (if l == l0 then 1 else 0) }) hgW hal_mem' hoSz hoCSz fun l _ =>
            ⟨rfl, rfl, by cases (l == l0) <;> rfl⟩⟩⟩
    | broadcastFirst =>
      rw [hck] at h; dsimp only at h
      obtain ⟨v, s1, h1, h2⟩ := sm_bind_ok h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
      have hs1 := arg_pure_state h1; subst hs1
      refine ⟨SLe.refl _, by rw [foldl_set!_size, hoSz], fun e _ actC ha outsC hoCSz => ?_⟩
      obtain ⟨-, -, -, vc, hvc, hokv⟩ := sm_arg_ok ha h1
      exact ⟨(l0 :: rest).foldl (fun o l => o.set! l { val := vc }) outsC,
        by unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; dsimp only; rw [hvc]; rfl,
        by rw [foldl_set!_size, hoCSz],
        symCollSubgroup_foldl_set!_ok (fS := fun _ => v) (fC := fun _ => { val := vc })
          hgW hal_mem' hoSz hoCSz fun _ _ => ⟨rfl, rfl, hokv⟩⟩
    | shuffle | broadcast | shuffleXor | shuffleDown | shuffleUp | rotateDown | rotateUp | fillUp _ | fillDown _ =>
      obtain ⟨le1, ho'Sz, hres⟩ := symCollSubgroup_shuffle_loop_ok hactSz hW0 hW32 hgW hal_mem' (by rw [hck]) hoSz
        (by rw [hck] at h; exact h)
      refine ⟨le1, ho'Sz, fun e hge actC ha outsC hoCSz => ?_⟩
      obtain ⟨outsC', hoC', hoC'Sz, hoC'OK⟩ := hres e hge actC ha outsC hoCSz
      refine ⟨outsC', by unfold collSubgroupC; dsimp only; rw [hal_eq_on e actC ha, hal, hck]; exact hoC', hoC'Sz, fun l hl => ?_⟩
      by_cases hcond : g ≤ l ∧ l < g + W ∧ (act[l]!).isSome = true
      · have hmem := (hal_mem' l).mpr hcond; have h1' := hoC'OK l hl
        simp only [hcond, hmem, ↓reduceIte] at h1' ⊢; exact .inr h1'
      · have hnot : l ∉ l0 :: rest := fun hm => hcond ((hal_mem' l).mp hm); have h1' := hoC'OK l hl
        simp only [hcond, hnot, ↓reduceIte] at h1' ⊢; exact h1'

theorem symCombine_ok {c : Coll} {act : Array (Option (Array SV))} {outs : Array SV} {ss ss' : SS}
    (h : (symCombine c act).run ss = .ok (outs, ss')) :
    SLe ss ss' ∧ outs.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ outsC : Array Out, collAll c actC = .ok outsC ∧ outsC.size = SIMD ∧
        ∀ l < SIMD, (act[l]!).isSome = true →
          (c.kind = .sync ∨ (outsC[l]!.inactive = false ∧ outsC[l]!.approx = false ∧
            SVOK e.V outs[l]! outsC[l]!.val)) := by
  unfold symCombine at h
  obtain ⟨hsz, h⟩ := sm_ite_unsup_ok h
  have hactSz : act.size = SIMD := beq_iff_eq.mp hsz
  by_cases hmma : ∃ rk, c.kind = .mma rk
  · obtain ⟨rk, hk⟩ := hmma; rw [hk] at h
    obtain ⟨hle, hosz, hmma⟩ := symMmaAll_ok h
    refine ⟨hle, hosz, fun e hge actC ha => ?_⟩
    obtain ⟨outsC, hmC, hmCSz, hmCOK⟩ := hmma e hge actC ha
    exact ⟨outsC, by unfold collAll; rw [hk]; exact hmC, hmCSz, fun l hl hon => .inr (hmCOK l hl hon)⟩
  have hnm : ∀ rk, c.kind ≠ .mma rk := fun rk hk => hmma ⟨rk, hk⟩
  have h' : ((List.range (SIMD / (if c.quad then 4 else SIMD))).foldlM (fun outs gi =>
      symCollSubgroup c act (gi * (if c.quad then 4 else SIMD)) (if c.quad then 4 else SIMD) outs)
      (Array.replicate SIMD .unset)).run ss = .ok (outs, ss') := by
    cases hk : c.kind <;> rw [hk] at h
    all_goals first | exact (hnm _ hk).elim | exact h
  let W := if c.quad then 4 else SIMD
  have hpowW : ∃ m, W = 2 ^ m := by cases hc : c.quad with | true => exact ⟨2, by simp [W, hc]⟩ | false => exact ⟨5, by simp [W, hc]; rfl⟩
  have hW32 : W ≤ SIMD := by cases hc : c.quad <;> simp [W, hc, SIMD]
  have hWdiv : SIMD / W * W = SIMD := by cases hc : c.quad <;> simp [W, hc, SIMD]
  obtain ⟨hle, hoSz, hres⟩ := sm_foldlM_ok (List.range (SIMD / W))
    (fun done acc s => acc.size = SIMD ∧
      ∀ e, Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        ∃ outsC : Array Out,
          (done.foldlM (fun o gi => collSubgroupC c actC (gi * W) W o) (Array.replicate SIMD default)) = .ok outsC ∧
          outsC.size = SIMD ∧
          ∀ l < done.length * W, (act[l]!).isSome = true →
            c.kind = .sync ∨ (outsC[l]!.inactive = false ∧ outsC[l]!.approx = false ∧
              SVOK e.V acc[l]! outsC[l]!.val))
    (fun done gi _ acc s acc1 s1 hdone ⟨haccSz, hprev⟩ hst => by
      have hgi := range_elem hdone
      have hgi_lt : gi < SIMD / W := by have := congrArg List.length hdone; simp at this; omega
      have hbound : gi * W + W ≤ SIMD := by
        have := Nat.mul_le_mul_right W (show gi + 1 ≤ SIMD / W by omega)
        rw [Nat.add_mul, Nat.one_mul, hWdiv] at this; exact this
      obtain ⟨hle, hacc1Sz, hsub⟩ := symCollSubgroup_ok hactSz hpowW hW32 hbound haccSz hst
      refine ⟨hle, hacc1Sz, fun e hge actC ha => ?_⟩
      obtain ⟨oC0, hoC0, hoC0Sz, hoC0OK⟩ := hprev e (hge.mono hle) actC ha
      obtain ⟨oC1, hoC1, hoC1Sz, hoC1OK⟩ := hsub e hge actC ha oC0 hoC0Sz
      refine ⟨oC1, by rw [List.foldlM_append, hoC0]; simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil, hoC1]; rfl,
        hoC1Sz, fun l hl hon => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      have hl_lt : l < SIMD := by rw [Nat.add_mul, Nat.one_mul, ← hgi] at hl; omega
      have h1' := hoC1OK l hl_lt
      by_cases hlt : l < done.length * W
      · have hnot : ¬ (gi * W ≤ l ∧ l < gi * W + W ∧ (act[l]!).isSome = true) := by rw [hgi]; omega
        simp only [hnot, ↓reduceIte] at h1'; rw [h1'.1, h1'.2]; exact hoC0OK l hlt hon
      · have hin : gi * W ≤ l ∧ l < gi * W + W ∧ (act[l]!).isSome = true := by
          rw [Nat.add_mul, Nat.one_mul] at hl; rw [hgi]; exact ⟨by omega, by omega, hon⟩
        simp only [hin] at h1'
        rcases h1' with ⟨hsync, _, _⟩ | hok
        · exact .inl hsync
        · exact .inr hok)
    (List.range (SIMD / W)) [] (Array.replicate SIMD .unset) ss outs ss' rfl
    ⟨by simp, fun _ _ _ _ => ⟨Array.replicate SIMD default, rfl, by simp, fun _ h => by simp at h⟩⟩ h'
  refine ⟨hle, hoSz, fun e hge actC ha => ?_⟩
  obtain ⟨outsC, hoC, hoCSz, hoCOK⟩ := hres e hge actC ha
  exact ⟨outsC, by rw [collAll_eq_foldlM c hnm actC]; exact hoC, hoCSz,
    fun l hl hon => hoCOK l (by simpa [hWdiv] using hl) hon⟩

/-- For `simdgroup_barrier` (`.sync`), `symCombine` leaves every lane output `.unset`. -/
theorem symCombine_sync {c : Coll} (hsync : c.kind = .sync) {act : Array (Option (Array SV))}
    {outs : Array SV} {ss ss' : SS} (h : (symCombine c act).run ss = .ok (outs, ss')) :
    outs = Array.replicate SIMD .unset := by
  unfold symCombine at h
  obtain ⟨_, h⟩ := sm_ite_unsup_ok h
  simp only [hsync] at h
  exact (sm_foldlM_ok _ (fun _ acc _ => acc = Array.replicate SIMD .unset)
    (fun _ _ _ acc _ acc1 _ _ hacc hst => by
      subst hacc; unfold symCollSubgroup at hst; dsimp only at hst
      split at hst <;> (try simp only [hsync] at hst) <;>
        (obtain ⟨rfl, rfl⟩ := sm_pure_ok hst; exact ⟨SLe.refl _, rfl⟩))
    _ [] (Array.replicate SIMD .unset) ss outs ss' rfl rfl h).2

end AIRLean.Prove
