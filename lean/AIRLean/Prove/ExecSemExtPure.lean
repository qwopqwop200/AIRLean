import AIRLean.Prove.ExecSemCore

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

section Sim
variable {c : Code} {p : Eval.Prog}
  (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
  (e : SEnv) (pm : Concrete.Priv)

theorem wp_cond_unsup {cond p : Bool} {msg : String} {α : Type} {body : SM α} {s : SS}
    {Q : α → SS → Prop}
    (k : (cond = true → p = true) → Wp body s Q) :
    Wp (if cond = true then (if p = true then body else (unsup msg : SM Unit) >>= fun _ => body) else body) s Q := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact k fun h => nomatch h
  · simp only [↓reduceIte]
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact wp_bind wp_unsup
    · simp only [↓reduceIte]; exact k fun _ => rfl

private theorem array_extract_full {α : Type} (a : Array α) : a.extract 0 a.size = a := by
  apply Array.ext <;> simp

private theorem array_singleton_eq {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    #[a[0]!] = a := by
  apply Array.ext
  · simp [h]
  · intro i hi1 hi2
    have : i = 0 := by simp at hi1; omega
    subst this; simp [getElem!_pos a 0 (by omega)]

theorem svVecLen_none_toVal {V : Nat → PBV} : ∀ {svs : List SV},
    svVecLen svs = none → Int.V.vecLen (svs.map (SV.toVal V)).toArray = none := by
  intro svs h
  have hno : ∀ sv ∈ svs, ¬ (sv matches .vec _) := by
    induction svs with
    | nil => intro _ h1; cases h1
    | cons a l ih =>
      intro x hx
      cases a with
      | vec => simp [svVecLen] at h
      | _ =>
        simp only [svVecLen] at h
        cases hx with
        | head => simp
        | tail _ hx => exact ih h x hx
  unfold Int.V.vecLen
  suffices ∀ (l : List Val), (∀ v ∈ l, ¬ (v matches .vec _) ∧ ¬ (v matches .poison (.vec ..))) →
      (l.toArray.findSome? fun | .vec xs => some xs.size | .poison (.vec n _) => some n | _ => none) = none by
    apply this
    intro v hv
    obtain ⟨sv, hsv, rfl⟩ := List.mem_map.mp hv
    have h1 := hno sv hsv
    cases sv <;> simp [SV.toVal] at h1 ⊢
  intro l hl
  rw [Array.findSome?_eq_none_iff]
  intro v hv
  have h1 := hl v (by simpa using hv)
  cases v with
  | vec => exact absurd (by simp) h1.1
  | poison t => cases t <;> first | rfl | exact absurd (by simp) h1.2
  | _ => rfl

private theorem svVecLen_some_toVal {V : Nat → PBV} {svs : List SV} {n : Nat}
    (h : svVecLen svs = some n) : Int.V.vecLen (svs.map (SV.toVal V)).toArray = some n := by
  have hfind : ∀ (l : List SV), svVecLen l = some n →
      (l.map (SV.toVal V)).findSome? (fun | .vec xs => some xs.size | .poison (.vec m _) => some m | _ => none) = some n := by
    intro l
    induction l with
    | nil => intro h0; cases h0
    | cons a l ih =>
      intro h0
      cases a with
      | vec es =>
        simp only [svVecLen, Option.some.injEq] at h0
        simp [SV.toVal, toValList_eq_map, h0]
      | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
        simp only [svVecLen] at h0
        simp [SV.toVal, ih h0]
  unfold Int.V.vecLen
  rw [← Array.findSome?_toList, List.toList_toArray]
  exact hfind svs h

theorem svLane_mapM_toVal {V : Nat → PBV} {n : Nat} : ∀ {svs : List SV} {cols : List (List SV)},
    svs.mapM (svLane n) = some cols →
    cols.length = svs.length ∧
    (∀ c ∈ cols, c.length = n) ∧
    (svs.map (SV.toVal V)).toArray.mapM (Int.V.lanes n) =
      some (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray := by
  intro svs cols h
  have hgen : ∀ (l : List SV) (cs : List (List SV)), l.mapM (svLane n) = some cs →
      cs.length = l.length ∧ (∀ c ∈ cs, c.length = n) ∧
      (l.map (SV.toVal V)).mapM (Int.V.lanes n) =
        some (cs.map fun c => (c.map (SV.toVal V)).toArray) := by
    intro l
    induction l with
    | nil =>
      intro cs hc; simp only [List.mapM_nil, pure, Option.some.injEq] at hc; subst hc
      exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
    | cons a l ih =>
      intro cs hc
      simp only [List.mapM_cons, bind, Option.bind] at hc
      cases ha : svLane n a with
      | none => rw [ha] at hc; cases hc
      | some ca =>
        rw [ha] at hc
        cases hl : l.mapM (svLane n) with
        | none => rw [hl] at hc; cases hc
        | some cl =>
          rw [hl] at hc; simp only [pure, Option.some.injEq] at hc; subst hc
          obtain ⟨hlen, hclen, hmap⟩ := ih cl hl
          have h1 : ca.length = n ∧ Int.V.lanes n (a.toVal V) = some (ca.map (SV.toVal V)).toArray := by
            cases a with
            | vec es =>
              simp only [svLane] at ha
              split at ha
              · rename_i heq; simp only [Option.some.injEq] at ha; subst ha
                have heq' : es.length = n := by simpa using heq
                refine ⟨heq', ?_⟩
                simp [SV.toVal, toValList_eq_map, Int.V.lanes, heq']
              · cases ha
            | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
              simp only [svLane, Option.some.injEq] at ha; subst ha
              refine ⟨by simp, ?_⟩
              simp [SV.toVal, Int.V.lanes, List.map_replicate]
          refine ⟨by simp [hlen], fun c hc => ?_, ?_⟩
          · cases hc with
            | head => exact h1.1
            | tail _ hc => exact hclen c hc
          · simp only [List.map_cons, List.mapM_cons, h1.2, hmap]; rfl
  obtain ⟨h1, h2, h3⟩ := hgen svs cols h
  refine ⟨h1, h2, ?_⟩
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray, h3]; rfl

private theorem perLane_of_lanes {f : Array Val → R Val} {args : Array Val} {n : Nat}
    {ls : Array (Array Val)} {rs : List Val}
    (hv : Int.V.vecLen args = some n) (hl : args.mapM (Int.V.lanes n) = some ls)
    (hlen : rs.length = n)
    (hstep : ∀ i (h1 : i < n) (h2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i]) :
    Concrete.perLane f args = .ok (.vec rs.toArray) := by
  simp only [Concrete.perLane, Concrete.lanesOf, hv, hl, Option.map_some, Functor.map, Except.map]
  suffices ((Array.range n).map fun i => ls.map (·[i]!)).mapM f = .ok rs.toArray by rw [this]
  rw [Array.mapM_eq_mapM_toList]
  suffices ((List.range n).map fun i => ls.map (·[i]!)).mapM f = .ok rs by
    rw [Array.toList_map, Array.toList_range, this]; rfl
  have hgen : ∀ (k : Nat) (hk : k ≤ n) (r : List Val), r.length = k →
      (∀ i (h1 : i < k) (h2 : i < r.length), f (ls.map (·[i]!)) = .ok r[i]) →
      ((List.range k).map fun i => ls.map (·[i]!)).mapM f = .ok r := by
    intro k
    induction k with
    | zero => intro _ r hr _; cases r with | nil => rfl | cons => simp at hr
    | succ k ih =>
      intro hk r hr hall
      have hlast : ∀ (l : List Val) (hne : l ≠ []),
          l = l.dropLast ++ [l[l.length - 1]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp)] := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x t iht =>
          intro _
          cases t with
          | nil => rfl
          | cons y t' =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y t'), List.cons_append, List.length_cons,
              Nat.add_sub_cancel]
            have h1 := iht (List.cons_ne_nil y t')
            simp only [List.length_cons, Nat.add_sub_cancel] at h1
            conv => lhs; rw [h1]
            rfl
      have hrne : r ≠ [] := by intro h0; subst h0; simp at hr
      have hr_eq : r = r.dropLast ++ [r[k]'(by omega)] := by
        have h1 := hlast r hrne
        simpa [hr] using h1
      rw [List.range_succ, List.map_append, List.mapM_append, hr_eq]
      rw [ih (by omega) r.dropLast (by simp [hr]) (fun i h1 h2 => by
        rw [List.getElem_dropLast]; exact hall i (by omega) (by omega))]
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
        hall k (Nat.lt_succ_self k) (by omega)]; rfl
  exact hgen n (Nat.le_refl n) rs hlen hstep

private theorem intV_lift_of_lanes {f : Array Val → R Val} {args : Array Val} {n : Nat}
    {ls : Array (Array Val)} {rs : List Val}
    (hv : Int.V.vecLen args = some n) (hl : args.mapM (Int.V.lanes n) = some ls)
    (hlen : rs.length = n)
    (hstep : ∀ i (h1 : i < n) (h2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i]) :
    Int.V.lift f args = .ok (.vec rs.toArray) := by
  simp only [Int.V.lift, hv, hl]
  have hforIn_push : ∀ (l : List Nat) (g : Nat → R Val) (acc : Array Val),
      forIn l acc (fun i out => do let v ← g i; pure (ForInStep.yield (out.push v))) =
        (fun vs => acc ++ vs.toArray) <$> l.mapM g := by
    intro l g
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.forIn_cons, List.mapM_cons, bind_assoc, pure_bind, ih, map_bind]
      congr 1; funext v; simp only [← bind_pure_comp]; congr 1; funext vs; simp
  have hforIn_range : forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v))) =
      (fun vs => vs.toArray) <$> (List.range n).mapM (fun i => f (ls.map fun l => l[i]!)) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      ← List.range_eq_range', hforIn_push]
    simp
  have hmap : (List.range n).mapM (fun i => f (ls.map fun l => l[i]!)) = .ok rs := by
    have hgen : ∀ (k : Nat) (hk : k ≤ n) (r : List Val), r.length = k →
        (∀ i (h1 : i < k) (h2 : i < r.length), f (ls.map (·[i]!)) = .ok r[i]) →
        (List.range k).mapM (fun i => f (ls.map fun l => l[i]!)) = .ok r := by
      intro k
      induction k with
      | zero => intro _ r hr _; cases r with | nil => rfl | cons => simp at hr
      | succ k ih =>
        intro hk r hr hall
        have hlast : ∀ (l : List Val) (hne : l ≠ []),
            l = l.dropLast ++ [l[l.length - 1]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp)] := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons x t iht =>
            intro _
            cases t with
            | nil => rfl
            | cons y t' =>
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y t'), List.cons_append, List.length_cons,
                Nat.add_sub_cancel]
              have h1 := iht (List.cons_ne_nil y t')
              simp only [List.length_cons, Nat.add_sub_cancel] at h1
              conv => lhs; rw [h1]
              rfl
        have hrne : r ≠ [] := by intro h0; subst h0; simp at hr
        have hr_eq : r = r.dropLast ++ [r[k]'(by omega)] := by simpa [hr] using hlast r hrne
        rw [List.range_succ, List.mapM_append, hr_eq,
          ih (by omega) r.dropLast (by simp [hr]) (fun i h1 h2 => by
            rw [List.getElem_dropLast]; exact hall i (by omega) (by omega))]
        simp only [List.mapM_cons, List.mapM_nil, hall k (Nat.lt_succ_self k) (by omega)]; rfl
    exact hgen n (Nat.le_refl n) rs hlen hstep
  have hforIn_eq : forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v))) =
      .ok rs.toArray := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      ← List.range_eq_range', hforIn_push, hmap, Functor.map, Except.map, Array.empty_append]
  change (do
    let out ← forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v)))
    pure (Val.vec out)) = Except.ok (Val.vec rs.toArray)
  rw [hforIn_eq]; rfl

/-- Lift a `Concrete.perLane` call across `n > 0` scalar lanes. -/
private theorem lift_perLane_call {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty ety : Ty} {n : Nat} {svs : List SV} {cols : List (List SV)} {rs : List Val}
    {pm : Concrete.Priv} {V : Nat → PBV} {f : Array Val → R Val}
    (hlen : rs.length = n)
    (hvl : svVecLen svs = some n) (hcols : svs.mapM (svLane n) = some cols)
    (hnp : svs.all notPtr = true)
    (hnovec : ∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none)
    (hcall_r : ∀ args, args.size = svs.length →
      Concrete.call L ftz ctx name rty args pm.mem = (Concrete.perLane f args).map (fun v => (some v, pm.mem)))
    (hcall_e : ∀ args, args.size = svs.length →
      Concrete.call L ftz ctx name ety args pm.mem = (Concrete.perLane f args).map (fun v => (some v, pm.mem)))
    (hlanes : ∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) :
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm) := by
  obtain ⟨hclen, hcsz, hlanesM⟩ := svLane_mapM_toVal (V := V) hcols
  have hvlC := svVecLen_some_toVal (V := V) hvl
  have hpm : (svs.map (SV.toVal V)).toArray.mapM pm.val = .ok (svs.map (SV.toVal V)).toArray := by
    rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
  let ls := (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray
  have hlane_eq : ∀ i (hi : i < n),
      ls.map (·[i]!) = ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray := by
    intro i hi
    apply Array.toList_inj.mp
    simp only [ls, Array.toList_map, List.toList_toArray, List.map_map]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, Function.comp]
    have hj : j < cols.length := by simpa using hj1
    have hcj : cols[j].length = n := hcsz cols[j] (List.getElem_mem hj)
    rw [getElem!_pos (cols[j].map (SV.toVal V)).toArray i (by simp [hcj]; omega)]
    simp only [List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < cols[j].length), Option.getD_some]
  have hf : ∀ i (hi : i < n) (hi2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i] := by
    intro i hi hi2
    have hc := hlanes i hi hi2
    rw [hcall_e _ (by simp [hclen]), Concrete.perLane, Concrete.lanesOf, hnovec i hi] at hc
    rw [hlane_eq i hi]
    cases hf0 : f ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray with
    | error err => rw [hf0] at hc; cases hc
    | ok v =>
      rw [hf0] at hc
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hc
      rw [hc.1]
  simp only [Concrete.ops, hpm, bind, Except.bind]
  rw [hcall_r _ (by simp), perLane_of_lanes hvlC hlanesM hlen hf]
  rfl

/-- Lift an `Int.V.lift` call across `n > 0` scalar lanes (restricting `hcall_e` to `SV`-backed lists). -/
private theorem lift_intV_call' {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty ety : Ty} {n : Nat} {svs : List SV} {cols : List (List SV)} {rs : List Val}
    {pm : Concrete.Priv} {V : Nat → PBV} {f : Array Val → R Val}
    (hlen : rs.length = n)
    (hvl : svVecLen svs = some n) (hcols : svs.mapM (svLane n) = some cols)
    (hnp : svs.all notPtr = true)
    (hnovec : ∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none)
    (hcall_r : ∀ args v, args.size = svs.length → Int.V.lift f args = .ok v →
      Concrete.call L ftz ctx name rty args pm.mem = .ok (some v, pm.mem))
    (hcall_e : ∀ (l : List SV) v, l.length = svs.length →
      Concrete.call L ftz ctx name ety (l.map (SV.toVal V)).toArray pm.mem = .ok (some v, pm.mem) →
      Int.V.lift f (l.map (SV.toVal V)).toArray = .ok v)
    (hlanes : ∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) :
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm) := by
  obtain ⟨hclen, hcsz, hlanesM⟩ := svLane_mapM_toVal (V := V) hcols
  have hvlC := svVecLen_some_toVal (V := V) hvl
  have hpm : (svs.map (SV.toVal V)).toArray.mapM pm.val = .ok (svs.map (SV.toVal V)).toArray := by
    rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
  let ls := (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray
  have hlane_eq : ∀ i (hi : i < n),
      ls.map (·[i]!) = ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray := by
    intro i hi
    apply Array.toList_inj.mp
    simp only [ls, Array.toList_map, List.toList_toArray, List.map_map]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, Function.comp]
    have hj : j < cols.length := by simpa using hj1
    have hcj : cols[j].length = n := hcsz cols[j] (List.getElem_mem hj)
    rw [getElem!_pos (cols[j].map (SV.toVal V)).toArray i (by simp [hcj]; omega)]
    simp only [List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < cols[j].length), Option.getD_some]
  have hf : ∀ i (hi : i < n) (hi2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i] := by
    intro i hi hi2
    have hl := hcall_e (cols.map (·.getD i .unset)) _ (by simp [hclen]) (hlanes i hi hi2)
    rw [Int.V.lift, hnovec i hi] at hl
    rw [hlane_eq i hi]; exact hl
  simp only [Concrete.ops, hpm, bind, Except.bind]
  rw [hcall_r _ _ (by simp) (intV_lift_of_lanes hvlC hlanesM hlen hf)]
  rfl

/-- Concrete `Concrete.call` lifting property for a pure scalar intrinsic on `n` lanes. -/
def VecCallLift (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (name : String) (ety : Ty)
    (svs0 : List SV) (pm : Concrete.Priv) : Prop :=
  (∀ x ∈ svs0, ¬ (x matches .vec _)) ∧
  ∀ (n : Nat) (rty : Ty) (svs : List SV) (cols : List (List SV)) (rs : List Val) (V : Nat → PBV),
    L.resolve rty = .vec n ety → 0 < n → rs.length = n → svs.length = svs0.length →
    svs.all notPtr = true → svVecLen svs = some n → svs.mapM (svLane n) = some cols →
    (isLlvmAbs name = true → ¬ (svs.getD 1 .unset matches .vec _)) →
    (isExpect name = true → svs.getD 0 .unset matches .vec _) →
    (∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none) →
    (∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) →
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm)

private theorem concrete_call_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce")) :
    Concrete.call L ftz ctx name ty args m =
      match Concrete.laneTy (L.resolve ty) with
      | .float k =>
        (Concrete.perLane (Concrete.floatLane k (Float.llvmFloat b k ftz) name) args).map
          (fun v => (some v, m))
      | _ =>
        match Int.V.intrinsic name args with
        | .ok v => .ok (some v, m)
        | .error e => if Int.Wide.hasWide args then
            (Int.Wide.intrinsic name args).map (fun v => (some v, m)) else .error e := by
  have hnb2 : (b == "memcpy" || b == "memmove") = false := by simp [hb.2.1, hb.2.2.1]
  have hnb3 : (b == "memset") = false := by simp [hb.2.2.2.1]
  have hnb4 : (b == "assume" || b == "dbg") = false := by simp [hb.2.2.2.2.1, hb.2.2.2.2.2.1]
  have hnb5 : (b == "powi") = false := by simp [hb.2.2.2.2.2.2.1]
  have hnb6 : (b == "vector" && rest.head? == some "reduce") = false := by
    cases h1 : (b == "vector") <;> cases h2 : (rest.head? == some "reduce") <;> simp_all
  unfold Concrete.call
  dsimp only
  generalize hparts : name.splitOn "." = parts
  rw [hsp] at hparts
  split
  · rename_i dir _
    simp only [List.cons.injEq] at hparts; exact absurd hparts.2.1 hb.1
  · rename_i b' rest' _
    simp only [List.cons.injEq] at hparts; obtain ⟨_, rfl, rfl⟩ := hparts
    simp only [hnb2, hnb3, hnb4, hnb5, hnb6, Bool.false_eq_true, ↓reduceIte]
    cases Concrete.laneTy (L.resolve ty) with
    | float k => cases Concrete.perLane (Concrete.floatLane k (Float.llvmFloat b k ftz) name) args <;> rfl
    | _ =>
      cases Int.V.intrinsic name args with
      | ok v => rfl
      | error e =>
        cases Int.Wide.hasWide args with
        | false => rfl
        | true => cases Int.Wide.intrinsic name args <;> rfl
  · simp at hparts
  · rename_i _ h1 h2 _; exact absurd hparts.symm (h2 b rest)

private theorem llvm_perLane_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {kf : FKind} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.float kf) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  exact lift_perLane_call hlen hvl hcols hnp hnovec
    (fun args _ => by rw [concrete_call_llvm hsp hb, hrty]; rfl)
    (fun args _ => by rw [concrete_call_llvm hsp hb]; rfl) hlanes

private theorem air_perLane_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {kf : FKind} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false))
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.float kf) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  have hcall_eq : ∀ ty args, Concrete.laneTy (L.resolve ty) = .float kf →
      Concrete.call L ftz ctx name ty args pm.mem =
        (Concrete.perLane (Concrete.floatLane kf (Float.airFloat fam kf ftz) name) args).map
          (fun v => (some v, pm.mem)) := by
    intro ty args hlt
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h14, h15, h16⟩ := hfam
    unfold Concrete.call
    rw [hsp]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlt,
      Bool.false_eq_true, ↓reduceIte]
    cases Concrete.perLane (Concrete.floatLane kf (Float.airFloat fam kf ftz) name) args <;> rfl
  exact lift_perLane_call hlen hvl hcols hnp hnovec
    (fun args _ => hcall_eq rty args (by rw [hrty]; rfl))
    (fun args _ => hcall_eq (.float kf) args rfl) hlanes

private theorem air_convert_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rest : List String} {ety : Ty} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "air" :: "convert" :: rest) (hsz0 : svs0.length = 1)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name ety svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  have hcall_eq : ∀ ty (args : Array Val), args.size = svs.length →
      Concrete.call L ftz ctx name ty args pm.mem =
        (Concrete.perLane (fun xs => Concrete.convert ftz rest xs[0]!) args).map
          (fun v => (some v, pm.mem)) := by
    intro ty args hasz
    have h1 : args.size = 1 := by omega
    have hex : args.extract 0 1 = args := by rw [← h1]; exact array_extract_full args
    unfold Concrete.call; rw [hsp]; simp only [hex]
    cases Concrete.perLane (fun xs => Concrete.convert ftz rest xs[0]!) args <;> rfl
  exact lift_perLane_call hlen hvl hcols hnp hnovec (hcall_eq rty) (hcall_eq ety) hlanes

private theorem int_call_of_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {w : Nat} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hlt : Concrete.laneTy (L.resolve ty) = .int w) :
    Concrete.call L ftz ctx name ty args m =
      match Int.V.llvmIntr b rest args with
      | .ok v => .ok (some v, m)
      | .error e => if Int.Wide.hasWide args then
          (Int.Wide.intrinsic name args).map (fun v => (some v, m)) else .error e := by
  rw [concrete_call_llvm hsp hb, hlt]
  simp only [Int.V.intrinsic, hsp]

private theorem int_call_of_air {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {w : Nat} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false ∧ Concrete.isGetBuiltinFam fam = false))
    (hlt : Concrete.laneTy (L.resolve ty) = .int w) :
    Concrete.call L ftz ctx name ty args m =
      (Int.V.airIntr fam (rest.dropLast.contains "s") args).map (fun v => (some v, m)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h14, h15, h16, h17⟩ := hfam
  unfold Concrete.call; rw [hsp]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hlt,
    Bool.false_eq_true, ↓reduceIte, Int.V.intrinsic, hsp]
  cases Int.V.airIntr fam (rest.dropLast.contains "s") args <;> rfl

private theorem isWide_toVal_false {V : Nat → PBV} : ∀ (sv : SV), Int.Wide.isWide (sv.toVal V) = false
  | .int _ _ | .flt _ _ | .ptr _ _ _ | .agg _ | .unset => by unfold Int.Wide.isWide; rfl
  | .vec es => by
    simp only [SV.toVal, toValList_eq_map]
    conv => lhs; unfold Int.Wide.isWide
    refine any_attach_eq_false (es.map (SV.toVal V)).toArray Int.Wide.isWide fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (by simpa using hv)
    exact isWide_toVal_false x
termination_by sv => sizeOf sv

private theorem no_wide_of_svs {V : Nat → PBV} : ∀ {svs : List SV},
    Int.Wide.hasWide (svs.map (SV.toVal V)).toArray = false := by
  intro svs
  unfold Int.Wide.hasWide
  rw [← Array.any_toList, List.toList_toArray, Bool.eq_false_iff]
  intro ha
  obtain ⟨v, hv, hw⟩ := List.any_eq_true.mp ha
  obtain ⟨sv, _, rfl⟩ := List.mem_map.mp hv
  rw [isWide_toVal_false sv] at hw; cases hw

private theorem vec_call_of_pure_air {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    {g : Nat → Array UInt64 → R Val}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false ∧ Concrete.isGetBuiltinFam fam = false))
    (hair : ∀ args : Array Val, args.size = svs0.length →
      Int.V.airIntr fam (rest.dropLast.contains "s") args = Int.V.pure1 g args)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  refine lift_intV_call' hlen hvl hcols hnp hnovec
    (fun args v hasz h => by
      rw [int_call_of_air hsp hfam (by rw [hrty]; rfl), hair args (by omega)]
      change (Int.V.lift _ args).map _ = _; rw [h]; rfl)
    (fun l v hlsz h => by
      rw [int_call_of_air hsp hfam rfl, hair _ (by simp [hlsz, hsz])] at h
      cases hp : Int.V.pure1 g (l.map (SV.toVal V)).toArray with
      | ok v' =>
        rw [hp] at h; simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]; exact hp
      | error e => rw [hp] at h; cases h) hlanes

private theorem vec_call_of_pure_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    {g : Nat → Array UInt64 → R Val}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hllvm : ∀ args : Array Val, args.size = svs0.length →
      Int.V.llvmIntr b rest args = Int.V.pure1 g args)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  refine lift_intV_call' hlen hvl hcols hnp hnovec
    (fun args v hasz h => by
      rw [int_call_of_llvm hsp hb (by rw [hrty]; rfl), hllvm args (by omega)]
      change (match Int.V.lift _ args with | .ok v => _ | .error e => _) = _; rw [h])
    (fun l v hlsz h => by
      rw [int_call_of_llvm hsp hb rfl, hllvm _ (by simp [hlsz, hsz])] at h
      cases hp : Int.V.pure1 g (l.map (SV.toVal V)).toArray with
      | ok v' => rw [hp] at h; cases h; exact hp
      | error e => rw [hp, no_wide_of_svs] at h; cases h) hlanes

private theorem vec_call_of_expect {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "llvm" :: "expect" :: rest) (hsz0 : svs0.length = 2)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ hexp hnovec hlanes => ?_⟩
  have hexp_t : isExpect name = true := by unfold isExpect; rw [hsp]; rfl
  have hsv0_vec := hexp hexp_t
  match svs with
  | [a, b] =>
    cases a with
    | vec es =>
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind] at hcols
      have ha_lane : svLane n (.vec es) = if es.length == n then some es else none := rfl
      rw [ha_lane] at hcols
      by_cases hes : es.length = n
      · simp only [hes, beq_self_eq_true, ↓reduceIte, Option.bind_some] at hcols
        cases hb' : svLane n b with
        | none => rw [hb'] at hcols; simp at hcols
        | some cb =>
          rw [hb'] at hcols; simp only [Option.bind_some, pure, Option.some.injEq] at hcols; subst hcols
          have hpm : ([SV.vec es, b].map (SV.toVal V)).toArray.mapM pm.val =
              .ok ([SV.vec es, b].map (SV.toVal V)).toArray := by
            rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
          have hrs : rs = es.map (SV.toVal V) := by
            apply List.ext_getElem (by simp [hlen, hes])
            intro i hi1 hi2
            have hc := hlanes i (by omega) hi1
            have hb_ok : "expect" ≠ "lifetime" ∧ "expect" ≠ "memcpy" ∧ "expect" ≠ "memmove" ∧
                "expect" ≠ "memset" ∧ "expect" ≠ "assume" ∧ "expect" ≠ "dbg" ∧ "expect" ≠ "powi" ∧
                ¬ ("expect" = "vector" ∧ rest.head? = some "reduce") :=
              ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
            rw [int_call_of_llvm hsp hb_ok rfl] at hc
            simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i < es.length), Option.getD_some,
              Array.getElem?_eq_getElem (by simp : 0 < #[es[i].toVal V, (cb[i]?.getD .unset).toVal V].size),
              List.getElem_toArray, List.getElem_cons_zero, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hc
            simpa using hc.1.symm
          have hb_ok : "expect" ≠ "lifetime" ∧ "expect" ≠ "memcpy" ∧ "expect" ≠ "memmove" ∧
              "expect" ≠ "memset" ∧ "expect" ≠ "assume" ∧ "expect" ≠ "dbg" ∧ "expect" ≠ "powi" ∧
              ¬ ("expect" = "vector" ∧ rest.head? = some "reduce") :=
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
          simp only [Concrete.ops, hpm, bind, Except.bind]
          rw [int_call_of_llvm hsp hb_ok (by rw [hrty]; rfl)]
          simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, SV.toVal, toValList_eq_map,
            Array.getElem?_eq_getElem (by simp : 0 < #[Val.vec (es.map (SV.toVal V)).toArray, b.toVal V].size),
            List.getElem_toArray, List.getElem_cons_zero, pure, Except.pure, hrs]
          rfl
      · simp [hes] at hcols
    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => simp at hsv0_vec
  | [] | [_] | _ :: _ :: _ :: _ => simp at hsz hsz0; omega

private theorem vec_call_of_llvm_abs {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name sfx : String}
    {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = ["llvm", "abs", sfx]) (hsz0 : svs0.length = 2)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols habs _ hnovec hlanes => ?_⟩
  have habs_t : isLlvmAbs name = true := by unfold isLlvmAbs; rw [hsp]; rfl
  have hnotvec1 := habs habs_t
  have hb_ok : "abs" ≠ "lifetime" ∧ "abs" ≠ "memcpy" ∧ "abs" ≠ "memmove" ∧
      "abs" ≠ "memset" ∧ "abs" ≠ "assume" ∧ "abs" ≠ "dbg" ∧ "abs" ≠ "powi" ∧
      ¬ ("abs" = "vector" ∧ ([sfx] : List String).head? = some "reduce") :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
  match svs with
  | [a, b] =>
    cases a with
    | vec es =>
      have hb_lane : svLane n b = some (List.replicate n b) := by
        cases b with
        | vec _ => exact absurd (by simp) hnotvec1
        | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => rfl
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, hb_lane] at hcols
      have ha_lane : svLane n (.vec es) = if es.length == n then some es else none := rfl
      rw [ha_lane] at hcols
      by_cases hes : es.length = n
      · simp only [hes, beq_self_eq_true, ↓reduceIte, Option.bind_some, pure, Option.some.injEq] at hcols
        subst hcols
        have hpm : ([SV.vec es, b].map (SV.toVal V)).toArray.mapM pm.val =
            .ok ([SV.vec es, b].map (SV.toVal V)).toArray := by
          rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
        have h0 := hlanes 0 hn (by omega)
        rw [int_call_of_llvm hsp hb_ok rfl] at h0
        simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < es.length),
          List.getElem?_replicate, hn, ↓reduceIte, Option.getD_some,
          Array.getElem?_eq_getElem (by simp : 1 < #[es[0].toVal V, b.toVal V].size),
          List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at h0
        cases hfl : Int.V.flag (some (b.toVal V)) with
        | error e =>
          rw [hfl] at h0
          have hnw : Int.Wide.hasWide #[es[0].toVal V, b.toVal V] = false := by
            simpa using (no_wide_of_svs (V := V) (svs := [es[0], b]))
          simp [bind, Except.bind, hnw] at h0
        | ok p =>
          have hlift : Int.V.pure1 (fun w xs => Int.abs p w xs[0]!) #[(SV.vec es).toVal V] =
              .ok (.vec rs.toArray) := by
            have hvl1 : Int.V.vecLen #[(SV.vec es).toVal V] = some n := by
              simp [SV.toVal, toValList_eq_map, Int.V.vecLen, hes]
            have hl1 : (#[(SV.vec es).toVal V]).mapM (Int.V.lanes n) =
                some #[(es.map (SV.toVal V)).toArray] := by
              rw [Array.mapM_eq_mapM_toList]; simp [SV.toVal, toValList_eq_map, Int.V.lanes, hes]
            refine intV_lift_of_lanes hvl1 hl1 hlen fun i hi hi2 => ?_
            have hci := hlanes i hi hi2
            rw [int_call_of_llvm hsp hb_ok rfl] at hci
            have hnovi : Int.V.vecLen #[es[i].toVal V] = none := by
              have hni := hnovec i hi
              simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : i < es.length),
                List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some] at hni
              unfold Int.V.vecLen at hni ⊢
              rw [Array.findSome?_eq_none_iff] at hni ⊢
              intro v hv; exact hni v (by simp at hv ⊢; exact Or.inl hv)
            simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i < es.length),
              List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some,
              Array.getElem?_eq_getElem (by simp : 0 < #[es[i].toVal V, b.toVal V].size),
              Array.getElem?_eq_getElem (by simp : 1 < #[es[i].toVal V, b.toVal V].size),
              List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, hfl,
              bind, Except.bind, Int.V.pure1, Int.V.lift, hnovi] at hci
            have heqi : (#[(es.map (SV.toVal V)).toArray]).map (·[i]!) = #[es[i].toVal V] := by
              apply Array.toList_inj.mp
              have hget : (es.map (SV.toVal V)).toArray[i]! = es[i].toVal V := by
                rw [getElem!_pos _ i (by simp [hes]; omega)]; simp
              simp [hget]
            rw [heqi]
            have hnw : Int.Wide.hasWide #[es[i].toVal V, b.toVal V] = false := by
              simpa using (no_wide_of_svs (V := V) (svs := [es[i], b]))
            cases hi0 : Int.V.ints #[es[i].toVal V] with
            | error err =>
              rw [hi0, hnw] at hci; cases hci
            | ok opt =>
              rw [hi0] at hci
              cases opt with
              | some p' =>
                obtain ⟨w', xs'⟩ := p'
                dsimp only at hci
                simp only [bind, Except.bind, hi0]
                cases ha0 : Int.abs p w' xs'[0]! with
                | error err => rw [ha0, hnw] at hci; cases hci
                | ok v' =>
                  rw [ha0] at hci
                  simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hci
                  rw [← hci.1]
              | none =>
                dsimp only at hci
                simp only [bind, Except.bind, hi0]
                cases hw0 : Int.V.width #[es[i].toVal V] with
                | error err => rw [hw0, hnw] at hci; cases hci
                | ok w0 =>
                  rw [hw0] at hci
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hci
                  rw [← hci.1]; rfl
          simp only [Concrete.ops, hpm, bind, Except.bind]
          rw [int_call_of_llvm hsp hb_ok (by rw [hrty]; rfl)]
          simp only [Int.V.llvmIntr, List.map_cons, List.map_nil,
            Array.getElem?_eq_getElem (by simp : 0 < #[(SV.vec es).toVal V, b.toVal V].size),
            Array.getElem?_eq_getElem (by simp : 1 < #[(SV.vec es).toVal V, b.toVal V].size),
            List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, hfl,
            bind, Except.bind, hlift]
          rfl
      · simp [hes] at hcols
    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
      cases b with
      | vec _ => exact absurd (by simp) hnotvec1
      | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => simp [svVecLen] at hvl
  | [] | [_] | _ :: _ :: _ :: _ => simp at hsz hsz0; omega

private theorem llvm_b_ok {b : String} {rest : List String}
    (h : b ∈ ["fma", "fmuladd", "fshl", "fshr", "sadd", "uadd", "ssub", "usub",
              "smin", "smax", "umin", "umax", "fabs", "floor", "ceil", "trunc",
              "round", "roundeven", "rint", "nearbyint", "sqrt", "minnum", "maxnum", "minimum", "maximum"]) :
    b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
      b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce") := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun hc => absurd hc.1 (by decide)⟩

private theorem stripPrec_eq_self {s : String}
    (hf : ¬ ("fast_".toList <+: s.toList)) (hp : ¬ ("precise_".toList <+: s.toList)) :
    Float.stripPrec s = s := by
  have hnone : ∀ (p : String), ¬ (p.toList <+: s.toList) → (s.dropPrefix? p) = none := by
    intro p hnp
    have hs : s.toSlice.startsWith p = false := by
      cases h : s.toSlice.startsWith p
      · rfl
      · exfalso
        have : p.toList <+: s.toList := by
          simpa [String.copy_toSlice] using String.Slice.startsWith_string_iff.mp h
        exact hnp this
    have hsk : s.toSlice.skipPrefix? p = none := by
      rw [String.Slice.skipPrefix?_eq_none_iff]; simp [hs]
    simp [String.dropPrefix?, String.Slice.dropPrefix?, hsk]
  simp [Float.stripPrec, hnone "fast_" hf, hnone "precise_" hp]

private theorem air_fam_plain {fam : String}
    (h : fam ∈ ["clamp", "max3", "min3", "abs", "abs_diff", "median3", "rotate",
                "add_sat", "sub_sat", "hadd", "rhadd", "mul_hi", "mad_hi", "max", "min", "fma"]) :
    (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
      fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
      fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
      fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
    (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
      Concrete.isGeomOrPackFam fam = false ∧ Concrete.isGetBuiltinFam fam = false) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide, ?_, by decide⟩
    rw [Concrete.isGeomOrPackFam, stripPrec_eq_self (by decide) (by decide)]
    decide

private theorem extract_eq_self {α : Type} (a : Array α) {n : Nat} (h : a.size = n) :
    a.extract 0 n = a := by
  subst h; exact array_extract_full a

theorem extPureScalar_vecCallLift {c : Code} {ctx : ThreadCtx} {ety : Ty} {name : String}
    {svs0 : List SV} {pm : Concrete.Priv} {s s' : SS} {sv : SV}
    (h : (extPureScalar c ety name svs0).run s = .ok (sv, s'))
    (hety : (∃ w, ety = .int w) ∨ (∃ kf, ety = .float kf))
    (hnorm : isNormFC name = false) :
    VecCallLift c.L c.ftz ctx name ety svs0 pm := by
  have hres : c.L.resolve ety = ety := by
    rcases hety with ⟨w, h1⟩ | ⟨kf, h1⟩ <;> rw [h1] <;> rfl
  clear hety
  have hfloat : ∀ {kf}, isFloatTy (c.L.resolve ety) kf = true → ety = .float kf := by
    intro kf h1; rw [hres] at h1; cases ety <;> simp [isFloatTy] at h1; exact congrArg Ty.float h1
  have hint : ∀ {w}, isIntTy (c.L.resolve ety) w = true → ety = .int w := by
    intro w h1; rw [hres] at h1; cases ety <;> simp [isIntTy] at h1; exact congrArg Ty.int h1
  have hif : ∀ {α : Type} {a : α} (b : Bool) (m : SM α) (msg : String),
      ((do (unless b do unsup msg); m) : SM α).run s = .ok (a, s') → b = true := by
    intro α a b m msg hu
    cases b with
    | true => rfl
    | false => simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hu
  have hnv1 : ∀ {x : SV}, ¬ (x matches .vec _) → ∀ y ∈ [x], ¬ (y matches .vec _) := by
    intro x hx y hy; simp at hy; subst hy; exact hx
  have hnv2 : ∀ {x y : SV}, ¬ (x matches .vec _) → ¬ (y matches .vec _) → ∀ z ∈ [x, y], ¬ (z matches .vec _) := by
    intro x y hx hy z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have hnv3 : ∀ {x y z : SV}, ¬ (x matches .vec _) → ¬ (y matches .vec _) → ¬ (z matches .vec _) →
      ∀ u ∈ [x, y, z], ¬ (u matches .vec _) := by
    intro x y z hx hy hz u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
  unfold extPureScalar at h
  split at h
  · rename_i hfma
    split at h
    · rename_i kf x k' y k'' z
      have hk : (kf == k' && kf == k'' && isFloatTy (c.L.resolve ety) kf) = true := by
        cases h0 : (kf == k' && kf == k'' && isFloatTy (c.L.resolve ety) kf)
        · rw [h0] at h; cases h
        · rfl
      simp only [Bool.and_eq_true] at hk
      have heq := hfloat hk.2; subst heq
      unfold isFma at hfma
      split at hfma
      · rename_i sfx hsp
        exact llvm_perLane_lift hsp (llvm_b_ok (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · rename_i sfx hsp
        exact llvm_perLane_lift hsp (llvm_b_ok (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · rename_i sfx hsp
        exact air_perLane_lift hsp (let ⟨a, b, c, d, _⟩ := air_fam_plain (by decide); ⟨a, b, c, d⟩) (hnv3 (by simp) (by simp) (by simp))
      · cases hfma
    · cases h
  · split at h
    · rename_i left hfun
      split at h
      · rename_i w x w' y w'' z
        have hk : (w == w' && w == w'' && okW w && isIntTy (c.L.resolve ety) w) = true := by
          cases h0 : (w == w' && w == w'' && okW w && isIntTy (c.L.resolve ety) w)
          · rw [h0] at h; cases h
          · rfl
        simp only [Bool.and_eq_true] at hk
        have heq := hint hk.2; subst heq
        obtain ⟨sfx, hsp⟩ := funnel_split hfun
        cases left
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsp
          exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
            (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
            (hnv3 (by simp) (by simp) (by simp))
        · simp only [↓reduceIte] at hsp
          exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
            (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
            (hnv3 (by simp) (by simp) (by simp))
      · cases h
    · split at h
      · rename_i hexp
        split at h
        · rename_i w x w' y
          have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
            cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
            · rw [h0] at h; cases h
            · rfl
          simp only [Bool.and_eq_true] at hk
          have heq := hint hk.2; subst heq
          unfold isExpect at hexp
          split at hexp
          · rename_i rest hsp
            exact vec_call_of_expect hsp rfl (hnv2 (by simp) (by simp))
          · cases hexp
        · cases h
      · split at h
        · rename_i sg hcl
          split at h
          · rename_i w x w1 lo w2 hi
            have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
              cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
              · rw [h0] at h; cases h
              · rfl
            simp only [Bool.and_eq_true] at hk
            have heq := hint hk.2; subst heq
            unfold clampOf at hcl; split at hcl
            · rename_i sfx1 sfx2 hsp
              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                (hnv3 (by simp) (by simp) (by simp))
            · cases hcl
          · cases h
        · split at h
          · rename_i sg mx hmm3
            split at h
            · rename_i w x w1 y w2 z
              have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                · rw [h0] at h; cases h
                · rfl
              simp only [Bool.and_eq_true] at hk
              have heq := hint hk.2; subst heq
              unfold minmax3Of at hmm3; split at hmm3
              · rename_i sfx1 sfx2 hsp
                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                  (hnv3 (by simp) (by simp) (by simp))
              · rename_i sfx1 sfx2 hsp
                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                  (hnv3 (by simp) (by simp) (by simp))
              · cases hmm3
            · cases h
          · split at h
            · rename_i sg habs
              split at h
              · rename_i w x
                have hk : (okW w && isIntTy (c.L.resolve ety) w) = true := by
                  cases h0 : (okW w && isIntTy (c.L.resolve ety) w)
                  · rw [h0] at h; cases h
                  · rfl
                simp only [Bool.and_eq_true] at hk
                have heq := hint hk.2; subst heq
                unfold airAbsOf at habs; split at habs
                · rename_i sfx1 sfx2 hsp
                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                    (fun args hasz => by
                      have hs1 : args = #[args[0]!] := (array_singleton_eq (by simpa using hasz)).symm
                      rw [hs1]; simp [Int.V.airIntr]; rfl)
                    (hnv1 (by simp))
                · cases habs
              · cases h
            · split at h
              · rename_i sg had
                split at h
                · rename_i w x w' y
                  have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                    cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                    · rw [h0] at h; cases h
                    · rfl
                  simp only [Bool.and_eq_true] at hk
                  have heq := hint hk.2; subst heq
                  unfold absDiffOf at had; split at had
                  · rename_i sfx1 sfx2 hsp
                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                      (hnv2 (by simp) (by simp))
                  · cases had
                · cases h
              · split at h
                · rename_i sat dk dt sk hconv
                  obtain ⟨rest, st, hsp, _⟩ := IntObl.convertOf_split hconv
                  unfold extConvertVal at h
                  split at h
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · cases h
                · unfold extMoreVal at h
                  split at h
                  · rename_i sg hmed
                    split at h
                    · rename_i w x w1 y w2 z
                      have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                        cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                        · rw [h0] at h; cases h
                        · rfl
                      simp only [Bool.and_eq_true] at hk
                      have heq := hint hk.2; subst heq
                      unfold median3Of at hmed; split at hmed
                      · rename_i sfx1 sfx2 hsp
                        exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                          (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                          (hnv3 (by simp) (by simp) (by simp))
                      · cases hmed
                    · cases h
                  · split at h
                    · rename_i hrot
                      split at h
                      · rename_i w x w' y
                        have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                          cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                          · rw [h0] at h; cases h
                          · rfl
                        simp only [Bool.and_eq_true] at hk
                        have heq := hint hk.2; subst heq
                        unfold isRotate at hrot; split at hrot
                        · rename_i sfx hsp
                          exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                            (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                            (hnv2 (by simp) (by simp))
                        · cases hrot
                      · cases h
                    · split at h
                      · rename_i hlabs
                        split at h
                        · rename_i w x p
                          have hk : (okW w && isIntTy (c.L.resolve ety) w) = true := by
                            cases h0 : (okW w && isIntTy (c.L.resolve ety) w)
                            · rw [h0] at h; cases h
                            · rfl
                          simp only [Bool.and_eq_true] at hk
                          have heq := hint hk.2; subst heq
                          unfold isLlvmAbs at hlabs; split at hlabs
                          · rename_i sfx hsp
                            exact vec_call_of_llvm_abs hsp rfl (hnv2 (by simp) (by simp))
                          · cases hlabs
                        · cases h
                      · split at h
                        · rename_i sg isAdd hsat
                          split at h
                          · rename_i w x w' y
                            have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                              cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                              · rw [h0] at h; cases h
                              · rfl
                            simp only [Bool.and_eq_true] at hk
                            have heq := hint hk.2; subst heq
                            unfold satArithOf at hsat; split at hsat
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx1 sfx2 hsp
                              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx1 sfx2 hsp
                              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · cases hsat
                          · cases h
                        · split at h
                          · rename_i sg rnd hha
                            split at h
                            · rename_i w x w' y
                              have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                · rw [h0] at h; cases h
                                · rfl
                              simp only [Bool.and_eq_true] at hk
                              have heq := hint hk.2; subst heq
                              unfold haddOf at hha; split at hha
                              · rename_i sfx1 sfx2 hsp
                                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                  (hnv2 (by simp) (by simp))
                              · rename_i sfx1 sfx2 hsp
                                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                  (hnv2 (by simp) (by simp))
                              · cases hha
                            · cases h
                          · split at h
                            · rename_i sg isMad hmh
                              split at h
                              · rename_i w x w' y
                                have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                  cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                  · rw [h0] at h; cases h
                                  · rfl
                                simp only [Bool.and_eq_true] at hk
                                have heq := hint hk.2; subst heq
                                unfold mulHiOf at hmh; split at hmh
                                · rename_i sfx1 sfx2 hsp
                                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (hnv2 (by simp) (by simp))
                                · rename_i sfx1 sfx2 hsp; cases hmh
                                · cases hmh
                              · rename_i w x w1 y w2 z
                                have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                  cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                                  · rw [h0] at h; cases h
                                  · rfl
                                simp only [Bool.and_eq_true] at hk
                                have heq := hint hk.2; subst heq
                                unfold mulHiOf at hmh; split at hmh
                                · rename_i sfx1 sfx2 hsp; cases hmh
                                · rename_i sfx1 sfx2 hsp
                                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (hnv3 (by simp) (by simp) (by simp))
                                · cases hmh
                              · cases h
                            · split at h
                              · rename_i hnf; rw [hnorm] at hnf; cases hnf
                              · unfold extTailVal at h
                                split at h
                                · rename_i sg mx w x w' y hmm
                                  have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                    cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                    · rw [h0] at h; cases h
                                    · rfl
                                  simp only [Bool.and_eq_true] at hk
                                  have heq := hint hk.2; subst heq
                                  unfold minmaxOf at hmm; split at hmm
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx1 sfx2 hsp
                                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx1 sfx2 hsp
                                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · cases hmm
                                · rename_i kf x
                                  cases ho : fltIntr1 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : isFloatTy (c.L.resolve ety) kf = true := by
                                      cases h0 : isFloatTy (c.L.resolve ety) kf
                                      · rw [h0] at h; cases h
                                      · rfl
                                    have heq := hfloat hk; subst heq
                                    unfold fltIntr1 at ho; split at ho
                                    · rename_i b sfx hsp
                                      have hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧
                                          b ≠ "assume" ∧ b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ ([sfx] : List String).head? = some "reduce") := by
                                        split at ho
                                        · rename_i hb1; have : b = "fabs" := beq_iff_eq.mp hb1; subst this; exact llvm_b_ok (by decide)
                                        · split at ho
                                          · rename_i hb2
                                            simp only [Bool.or_eq_true, beq_iff_eq] at hb2
                                            rcases hb2 with (((rfl | rfl) | rfl) | rfl) | rfl <;> exact llvm_b_ok (by decide)
                                          · split at ho
                                            · rename_i hb3
                                              simp only [Bool.or_eq_true, beq_iff_eq] at hb3
                                              rcases hb3 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                            · cases ho
                                      exact llvm_perLane_lift hsp hb (hnv1 (by simp))
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1
                                              simp only [Bool.or_eq_true, beq_iff_eq] at h1
                                              rcases h1 with ((h1 | h1) | h1) | h1 <;> (rw [h1]; decide)
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · split at ho
                                                · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv1 (by simp))
                                    · cases ho
                                · rename_i kf x k' y
                                  cases ho : fltIntr2 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : (kf == k' && isFloatTy (c.L.resolve ety) kf) = true := by
                                      cases h0 : (kf == k' && isFloatTy (c.L.resolve ety) kf)
                                      · rw [h0] at h; cases h
                                      · rfl
                                    simp only [Bool.and_eq_true] at hk
                                    have heq := hfloat hk.2; subst heq
                                    unfold fltIntr2 at ho; split at ho
                                    · rename_i b sfx hsp
                                      have hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧
                                          b ≠ "assume" ∧ b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ ([sfx] : List String).head? = some "reduce") := by
                                        split at ho
                                        · rename_i hb1
                                          simp only [Bool.or_eq_true, beq_iff_eq] at hb1
                                          rcases hb1 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                        · split at ho
                                          · rename_i hb2
                                            simp only [Bool.or_eq_true, beq_iff_eq] at hb2
                                            rcases hb2 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                          · cases ho
                                      exact llvm_perLane_lift hsp hb (hnv2 (by simp) (by simp))
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · split at ho
                                                · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                · split at ho
                                                  · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                  · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv2 (by simp) (by simp))
                                    · cases ho
                                · rename_i kf x k1 y k2 z
                                  cases ho : fltIntr3 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : (kf == k1 && kf == k2 && isFloatTy (c.L.resolve ety) kf) = true := by
                                      cases h0 : (kf == k1 && kf == k2 && isFloatTy (c.L.resolve ety) kf)
                                      · rw [h0] at h; cases h
                                      · rfl
                                    simp only [Bool.and_eq_true] at hk
                                    have heq := hfloat hk.2; subst heq
                                    unfold fltIntr3 at ho; split at ho
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv3 (by simp) (by simp) (by simp))
                                    · cases ho
                                · cases h


end Sim

end AIRLean.Prove
