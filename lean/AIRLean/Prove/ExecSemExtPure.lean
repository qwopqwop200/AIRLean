import AIRLean.Prove.ExecSemCore

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

section Sim

theorem wp_cond_unsup {cond p : Bool} {msg : String} {α : Type} {body : SM α} {s : SS}
    {Q : α → SS → Prop}
    (k : (cond = true → p = true) → Wp body s Q) :
    Wp (if cond = true then (if p = true then body else (unsup msg : SM Unit) >>= fun _ => body) else body) s Q := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact k fun h => nomatch h
  · cases p
    · simp only [↓reduceIte, Bool.false_eq_true]; exact wp_bind wp_unsup
    · simp only [↓reduceIte]; exact k fun _ => rfl

private theorem array_extract_full {α : Type} (a : Array α) : a.extract 0 a.size = a := by
  apply Array.ext <;> simp

private theorem array_singleton_eq {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    #[a[0]!] = a := by
  apply Array.ext
  · simp [h]
  · intro i hi1 _; have : i = 0 := by simp at hi1; omega
    subst this; simp [getElem!_pos a 0 (by omega)]

theorem svVecLen_none_toVal {V : Nat → PBV} : ∀ {svs : List SV},
    svVecLen svs = none → Int.V.vecLen (svs.map (SV.toVal V)).toArray = none := by
  intro svs h
  have hno : ∀ sv ∈ svs, ¬ (sv matches .vec _) := by
    induction svs with
    | nil => intro _ h1; cases h1
    | cons a l ih =>
      intro x hx; cases a with
      | vec => simp [svVecLen] at h
      | _ => simp only [svVecLen] at h; cases hx with | head => simp | tail _ hx => exact ih h x hx
  unfold Int.V.vecLen
  rw [Array.findSome?_eq_none_iff]
  intro v hv
  obtain ⟨sv, hsv, rfl⟩ := List.mem_map.mp (by simpa using hv)
  have h1 := hno sv hsv
  cases sv <;> simp [SV.toVal] at h1 ⊢

private theorem svVecLen_some_toVal {V : Nat → PBV} {svs : List SV} {n : Nat}
    (h : svVecLen svs = some n) : Int.V.vecLen (svs.map (SV.toVal V)).toArray = some n := by
  have hfind : ∀ (l : List SV), svVecLen l = some n →
      (l.map (SV.toVal V)).findSome? (fun | .vec xs => some xs.size | .poison (.vec m _) => some m | _ => none) = some n := by
    intro l; induction l with
    | nil => intro h0; cases h0
    | cons a l ih =>
      intro h0; cases a with
      | vec es => simp only [svVecLen, Option.some.injEq] at h0; simp [SV.toVal, toValList_eq_map, h0]
      | _ => simp only [svVecLen] at h0; simp [SV.toVal, ih h0]
  unfold Int.V.vecLen; rw [← Array.findSome?_toList, List.toList_toArray]; exact hfind svs h

theorem svLane_mapM_toVal {V : Nat → PBV} {n : Nat} : ∀ {svs : List SV} {cols : List (List SV)},
    svs.mapM (svLane n) = some cols →
    cols.length = svs.length ∧ (∀ c ∈ cols, c.length = n) ∧
    (svs.map (SV.toVal V)).toArray.mapM (Int.V.lanes n) =
      some (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray := by
  intro svs cols h
  have hgen : ∀ (l : List SV) (cs : List (List SV)), l.mapM (svLane n) = some cs →
      cs.length = l.length ∧ (∀ c ∈ cs, c.length = n) ∧
      (l.map (SV.toVal V)).mapM (Int.V.lanes n) = some (cs.map fun c => (c.map (SV.toVal V)).toArray) := by
    intro l; induction l with
    | nil => intro cs hc; cases hc; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
    | cons a l ih =>
      intro cs hc; simp only [List.mapM_cons] at hc
      obtain ⟨ca, ha, h2⟩ := ProofUtil.option_bind_some hc
      obtain ⟨cl, hl, h3⟩ := ProofUtil.option_bind_some h2; cases h3
      obtain ⟨hlen, hclen, hmap⟩ := ih cl hl
      have h1 : ca.length = n ∧ Int.V.lanes n (a.toVal V) = some (ca.map (SV.toVal V)).toArray := by
        cases a with
        | vec es =>
          simp only [svLane] at ha; split at ha
          · rename_i heq; cases ha; have heq' : ca.length = n := by simpa using heq
            exact ⟨heq', by simp [SV.toVal, toValList_eq_map, Int.V.lanes, heq']⟩
          · cases ha
        | _ => cases ha; exact ⟨by simp, by simp [SV.toVal, Int.V.lanes, List.map_replicate]⟩
      refine ⟨by simp [hlen], fun c hc => by cases hc with | head => exact h1.1 | tail _ hc => exact hclen c hc,
        by simp only [List.map_cons, List.mapM_cons, h1.2, hmap]; rfl⟩
  obtain ⟨h1, h2, h3⟩ := hgen svs cols h
  exact ⟨h1, h2, by rw [Array.mapM_eq_mapM_toList, List.toList_toArray, h3]; rfl⟩

private theorem range_mapM_eq_ok {α ε : Type} {f : Nat → Except ε α} {n : Nat} {rs : List α}
    (hlen : rs.length = n) (hstep : ∀ i (h1 : i < n) (h2 : i < rs.length), f i = .ok rs[i]) :
    (List.range n).mapM f = .ok rs := by
  obtain ⟨rs', hm, hlen', hp⟩ := ProofUtil.list_mapM_range_except_ok (f := f) (n := n)
    (P := fun i v => ∀ hi : i < rs.length, v = rs[i])
    (fun i hi => ⟨rs[i]'(by omega), hstep i hi (by omega), fun _ => rfl⟩)
  rwa [show rs' = rs from List.ext_getElem (by omega) fun i h1 h2 => hp i h1 h2] at hm

private theorem perLane_of_lanes {f : Array Val → R Val} {args : Array Val} {n : Nat}
    {ls : Array (Array Val)} {rs : List Val}
    (hv : Int.V.vecLen args = some n) (hl : args.mapM (Int.V.lanes n) = some ls)
    (hlen : rs.length = n)
    (hstep : ∀ i (h1 : i < n) (h2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i]) :
    Concrete.perLane f args = .ok (.vec rs.toArray) := by
  simp only [Concrete.perLane, Concrete.lanesOf, hv, hl, Option.map_some, Functor.map, Except.map,
    Array.mapM_eq_mapM_toList, Array.toList_map, Array.toList_range]
  have hm := range_mapM_eq_ok (f := fun i => f (ls.map (·[i]!))) hlen hstep
  have hcomp : ((List.range n).map fun i => ls.map (·[i]!)).mapM f =
      (List.range n).mapM (fun i => f (ls.map (·[i]!))) := by
    have : ∀ l : List Nat, (l.map fun i => ls.map (·[i]!)).mapM f = l.mapM (fun i => f (ls.map (·[i]!))) := fun l => by
      induction l with | nil => rfl | cons a t ih => simp [List.mapM_cons, ih]
    exact this _
  rw [hcomp, hm]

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
    intro l g; induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc; simp only [List.forIn_cons, List.mapM_cons, bind_assoc, pure_bind, ih, map_bind]
      congr 1; funext v; simp only [← bind_pure_comp]; congr 1; funext vs; simp
  have hmap := range_mapM_eq_ok (f := fun i => f (ls.map fun l => l[i]!)) hlen hstep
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

private theorem svLane_setup {n : Nat} {svs : List SV} {cols : List (List SV)}
    {pm : Concrete.Priv} {V : Nat → PBV}
    (hvl : svVecLen svs = some n) (hcols : svs.mapM (svLane n) = some cols)
    (hnp : svs.all notPtr = true) :
    let ls := (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray
    cols.length = svs.length ∧
    Int.V.vecLen (svs.map (SV.toVal V)).toArray = some n ∧
    (svs.map (SV.toVal V)).toArray.mapM (Int.V.lanes n) = some ls ∧
    (svs.map (SV.toVal V)).toArray.mapM pm.val = .ok (svs.map (SV.toVal V)).toArray ∧
    ∀ i (hi : i < n), ls.map (·[i]!) = ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray := by
  obtain ⟨hclen, hcsz, hlanesM⟩ := svLane_mapM_toVal (V := V) hcols
  refine ⟨hclen, svVecLen_some_toVal (V := V) hvl, hlanesM,
    by rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl, fun i hi => ?_⟩
  apply Array.toList_inj.mp
  simp only [Array.toList_map, List.toList_toArray, List.map_map]
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp only [List.getElem_map, Function.comp]
  have hj : j < cols.length := by simpa using hj1
  have hcj : cols[j].length = n := hcsz cols[j] (List.getElem_mem hj)
  rw [getElem!_pos (cols[j].map (SV.toVal V)).toArray i (by simp [hcj]; omega)]
  simp only [List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < cols[j].length), Option.getD_some]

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
  obtain ⟨hclen, hvlC, hlanesM, hpm, hlane_eq⟩ := svLane_setup (pm := pm) (V := V) hvl hcols hnp
  simp only [Concrete.ops, hpm, bind, Except.bind]
  rw [hcall_r _ (by simp), perLane_of_lanes hvlC hlanesM hlen fun i hi hi2 => by
    have hc := hlanes i hi hi2
    rw [hcall_e _ (by simp [hclen]), Concrete.perLane, Concrete.lanesOf, hnovec i hi] at hc
    rw [hlane_eq i hi]
    cases hf0 : f ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray with
    | error _ => rw [hf0] at hc; cases hc
    | ok v => rw [hf0] at hc; simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hc; rw [hc.1]]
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
  obtain ⟨hclen, hvlC, hlanesM, hpm, hlane_eq⟩ := svLane_setup (pm := pm) (V := V) hvl hcols hnp
  simp only [Concrete.ops, hpm, bind, Except.bind]
  rw [hcall_r _ _ (by simp) (intV_lift_of_lanes hvlC hlanesM hlen fun i hi hi2 => by
    have hl := hcall_e (cols.map (·.getD i .unset)) _ (by simp [hclen]) (hlanes i hi hi2)
    rw [Int.V.lift, hnovec i hi] at hl; rw [hlane_eq i hi]; exact hl)]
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
  unfold Concrete.call; dsimp only
  generalize hparts : name.splitOn "." = parts; rw [hsp] at hparts
  split
  · simp only [List.cons.injEq] at hparts; exact absurd hparts.2.1 hb.1
  · simp only [List.cons.injEq] at hparts; obtain ⟨_, rfl, rfl⟩ := hparts
    simp only [hnb2, hnb3, hnb4, hnb5, hnb6, Bool.false_eq_true, ↓reduceIte]
    cases Concrete.laneTy (L.resolve ty) with
    | float k => cases Concrete.perLane (Concrete.floatLane k (Float.llvmFloat b k ftz) name) args <;> rfl
    | _ =>
      cases Int.V.intrinsic name args with
      | ok _ => rfl
      | error _ => cases Int.Wide.hasWide args with | false => rfl | true => cases Int.Wide.intrinsic name args <;> rfl
  · simp at hparts
  · rename_i _ _ h2 _; exact absurd hparts.symm (h2 b rest)

private theorem llvm_perLane_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {kf : FKind} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.float kf) svs0 pm :=
  ⟨hnv, fun _ _ _ _ _ _ hrty _ hlen _ hnp hvl hcols _ _ hnovec hlanes =>
    lift_perLane_call hlen hvl hcols hnp hnovec
      (fun _ _ => by rw [concrete_call_llvm hsp hb, hrty]; rfl)
      (fun _ _ => by rw [concrete_call_llvm hsp hb]; rfl) hlanes⟩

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
          (fun v => (some v, pm.mem)) := fun ty args hlt => by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h14, h15, h16⟩ := hfam
    unfold Concrete.call; rw [hsp]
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
          (fun v => (some v, pm.mem)) := fun ty args hasz => by
    have hex : args.extract 0 1 = args := by rw [← show args.size = 1 by omega]; exact array_extract_full args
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
  rw [concrete_call_llvm hsp hb, hlt]; simp only [Int.V.intrinsic, hsp]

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
    simp only [SV.toVal, toValList_eq_map]; conv => lhs; unfold Int.Wide.isWide
    refine any_attach_eq_false (es.map (SV.toVal V)).toArray Int.Wide.isWide fun v hv => ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (by simpa using hv); exact isWide_toVal_false x
termination_by sv => sizeOf sv

private theorem no_wide_of_svs {V : Nat → PBV} : ∀ {svs : List SV},
    Int.Wide.hasWide (svs.map (SV.toVal V)).toArray = false := fun {svs} => by
  unfold Int.Wide.hasWide
  exact Array.any_eq_false.mpr fun i hi => by
    have hi' : i < svs.length := by simpa using hi
    simp only [List.getElem_toArray, List.getElem_map]
    exact Bool.eq_false_iff.mp (isWide_toVal_false svs[i])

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
    VecCallLift L ftz ctx name (.int w) svs0 pm :=
  ⟨hnv, fun _ _ _ _ _ V hrty _ hlen hsz hnp hvl hcols _ _ hnovec hlanes =>
    lift_intV_call' hlen hvl hcols hnp hnovec
      (fun args _ hasz h => by
        rw [int_call_of_air hsp hfam (by rw [hrty]; rfl), hair args (by omega)]
        change (Int.V.lift _ args).map _ = _; rw [h]; rfl)
      (fun l _ hlsz h => by
        rw [int_call_of_air hsp hfam rfl, hair _ (by simp [hlsz, hsz])] at h
        cases hp : Int.V.pure1 g (l.map (SV.toVal V)).toArray with
        | ok _ => rw [hp] at h; simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rw [← h.1]; exact hp
        | error _ => rw [hp] at h; cases h) hlanes⟩

private theorem vec_call_of_pure_air_sg {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    {gT gF : Nat → Array UInt64 → R Val}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false ∧ Concrete.isGetBuiltinFam fam = false))
    (hT : ∀ args : Array Val, args.size = svs0.length → Int.V.airIntr fam true args = Int.V.pure1 gT args)
    (hF : ∀ args : Array Val, args.size = svs0.length → Int.V.airIntr fam false args = Int.V.pure1 gF args)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  cases hsg : rest.dropLast.contains "s"
  · exact vec_call_of_pure_air hsp hfam (fun args h => by rw [hsg]; exact hF args h) hnv
  · exact vec_call_of_pure_air hsp hfam (fun args h => by rw [hsg]; exact hT args h) hnv

private theorem vec_call_of_pure_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    {g : Nat → Array UInt64 → R Val}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hllvm : ∀ args : Array Val, args.size = svs0.length →
      Int.V.llvmIntr b rest args = Int.V.pure1 g args)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm :=
  ⟨hnv, fun _ _ _ _ _ V hrty _ hlen hsz hnp hvl hcols _ _ hnovec hlanes =>
    lift_intV_call' hlen hvl hcols hnp hnovec
      (fun args _ hasz h => by
        rw [int_call_of_llvm hsp hb (by rw [hrty]; rfl), hllvm args (by omega)]
        change (match Int.V.lift _ args with | .ok v => _ | .error e => _) = _; rw [h])
      (fun l _ hlsz h => by
        rw [int_call_of_llvm hsp hb rfl, hllvm _ (by simp [hlsz, hsz])] at h
        cases hp : Int.V.pure1 g (l.map (SV.toVal V)).toArray with
        | ok _ => rw [hp] at h; cases h; exact hp
        | error _ => rw [hp, no_wide_of_svs] at h; cases h) hlanes⟩

private theorem llvm_b_ok {b : String} {rest : List String}
    (h : b ∈ ["fma", "fmuladd", "fshl", "fshr", "sadd", "uadd", "ssub", "usub",
              "smin", "smax", "umin", "umax", "fabs", "floor", "ceil", "trunc",
              "round", "roundeven", "rint", "nearbyint", "sqrt", "minnum", "maxnum",
              "minimum", "maximum", "expect", "abs"]) :
    b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
      b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce") := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun hc => absurd hc.1 (by decide)⟩

private theorem vec_call_of_expect {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "llvm" :: "expect" :: rest) (hsz0 : svs0.length = 2)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ hexp _ hlanes => ?_⟩
  have hsv0_vec := hexp (by unfold isExpect; rw [hsp]; rfl)
  have hb_ok := llvm_b_ok (b := "expect") (rest := rest) (by decide)
  match svs with
  | [a, b] =>
    cases a with
    | vec es =>
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind] at hcols
      change (if es.length == n then some es else none).bind _ = some cols at hcols
      by_cases hes : es.length = n
      · simp only [hes, beq_self_eq_true, ↓reduceIte, Option.bind_some] at hcols
        obtain ⟨cb, hcb, hcols'⟩ := ProofUtil.option_bind_some hcols; cases hcols'
        have hpm : ([SV.vec es, b].map (SV.toVal V)).toArray.mapM pm.val =
            .ok ([SV.vec es, b].map (SV.toVal V)).toArray := by
          rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
        have hrs : rs = es.map (SV.toVal V) := by
          apply List.ext_getElem (by simp [hlen, hes])
          intro i hi1 _
          have hc := hlanes i (by omega) hi1
          rw [int_call_of_llvm hsp hb_ok rfl] at hc
          simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : i < es.length), Option.getD_some,
            Array.getElem?_eq_getElem (by simp : 0 < (es[i].toVal V :: (cb.map fun x => x[i]?.getD SV.unset).map (SV.toVal V)).toArray.size),
            List.getElem_toArray, List.getElem_cons_zero, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hc
          simpa using hc.1.symm
        simp only [Concrete.ops, hpm, bind, Except.bind]
        rw [int_call_of_llvm hsp hb_ok (by rw [hrty]; rfl)]
        simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, SV.toVal, toValList_eq_map,
          Array.getElem?_eq_getElem (by simp : 0 < #[Val.vec (es.map (SV.toVal V)).toArray, b.toVal V].size),
          List.getElem_toArray, List.getElem_cons_zero, pure, Except.pure, hrs]; rfl
      · simp [hes] at hcols
    | _ => simp at hsv0_vec
  | [] | [_] | _ :: _ :: _ :: _ => simp at hsz hsz0; omega

private theorem vec_call_of_llvm_abs {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name sfx : String}
    {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = ["llvm", "abs", sfx]) (hsz0 : svs0.length = 2)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols habs _ hnovec hlanes => ?_⟩
  have hnotvec1 := habs (by unfold isLlvmAbs; rw [hsp]; rfl)
  have hb_ok := llvm_b_ok (b := "abs") (rest := [sfx]) (by decide)
  match svs with
  | [a, b] =>
    cases a with
    | vec es =>
      have hb_lane : svLane n b = some (List.replicate n b) := by
        cases b with | vec _ => exact absurd (by simp) hnotvec1 | _ => rfl
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, hb_lane] at hcols
      change (if es.length == n then some es else none).bind _ = some cols at hcols
      by_cases hes : es.length = n
      · simp only [hes, beq_self_eq_true, ↓reduceIte, Option.bind_some, pure, Option.some.injEq] at hcols
        subst hcols
        have hpm : ([SV.vec es, b].map (SV.toVal V)).toArray.mapM pm.val =
            .ok ([SV.vec es, b].map (SV.toVal V)).toArray := by
          rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
        have hnw : ∀ x : SV, Int.Wide.hasWide #[x.toVal V, b.toVal V] = false := fun x => by
          simpa using (no_wide_of_svs (V := V) (svs := [x, b]))
        have h0 := hlanes 0 hn (by omega)
        rw [int_call_of_llvm hsp hb_ok rfl] at h0
        simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < es.length), List.getElem?_replicate, hn, ↓reduceIte,
          Option.getD_some, Array.getElem?_eq_getElem (by simp : 1 < #[es[0].toVal V, b.toVal V].size),
          List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at h0
        cases hfl : Int.V.flag (some (b.toVal V)) with
        | error _ => rw [hfl] at h0; simp [bind, Except.bind, hnw] at h0
        | ok p =>
          have hlift : Int.V.pure1 (fun w xs => Int.abs p w xs[0]!) #[(SV.vec es).toVal V] =
              .ok (.vec rs.toArray) := by
            have hvl1 : Int.V.vecLen #[(SV.vec es).toVal V] = some n := by
              simp [SV.toVal, toValList_eq_map, Int.V.vecLen, hes]
            have hl1 : (#[(SV.vec es).toVal V]).mapM (Int.V.lanes n) =
                some #[(es.map (SV.toVal V)).toArray] := by
              rw [Array.mapM_eq_mapM_toList]; simp [SV.toVal, toValList_eq_map, Int.V.lanes, hes]
            refine intV_lift_of_lanes hvl1 hl1 hlen fun i hi hi2 => ?_
            have hci := hlanes i hi hi2; rw [int_call_of_llvm hsp hb_ok rfl] at hci
            have hnovi : Int.V.vecLen #[es[i].toVal V] = none := by
              have hni := hnovec i hi
              simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : i < es.length), List.getElem?_replicate, hi,
                ↓reduceIte, Option.getD_some] at hni
              unfold Int.V.vecLen at hni ⊢; rw [Array.findSome?_eq_none_iff] at hni ⊢
              intro v hv; exact hni v (by simp at hv ⊢; exact Or.inl hv)
            simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i < es.length), List.getElem?_replicate, hi,
              ↓reduceIte, Option.getD_some,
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
            cases hi0 : Int.V.ints #[es[i].toVal V] with
            | error _ => rw [hi0, hnw] at hci; cases hci
            | ok opt =>
              rw [hi0] at hci; cases opt with
              | some p' =>
                obtain ⟨w', xs'⟩ := p'; simp only [bind, Except.bind, hi0] at hci ⊢
                cases ha0 : Int.abs p w' xs'[0]! with
                | error _ => rw [ha0, hnw] at hci; cases hci
                | ok _ => rw [ha0] at hci; simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hci; rw [hci.1]
              | none =>
                simp only [bind, Except.bind, hi0] at hci ⊢
                cases hw0 : Int.V.width #[es[i].toVal V] with
                | error _ => rw [hw0, hnw] at hci; cases hci
                | ok _ => rw [hw0] at hci; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hci; simp only [pure, Except.pure, hci.1]
          simp only [Concrete.ops, hpm, bind, Except.bind]
          rw [int_call_of_llvm hsp hb_ok (by rw [hrty]; rfl)]
          simp only [Int.V.llvmIntr, List.map_cons, List.map_nil,
            Array.getElem?_eq_getElem (by simp : 0 < #[(SV.vec es).toVal V, b.toVal V].size),
            Array.getElem?_eq_getElem (by simp : 1 < #[(SV.vec es).toVal V, b.toVal V].size),
            List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, hfl,
            bind, Except.bind, hlift]; rfl
      · simp [hes] at hcols
    | _ => cases b with | vec _ => exact absurd (by simp) hnotvec1 | _ => simp [svVecLen] at hvl
  | [] | [_] | _ :: _ :: _ :: _ => simp at hsz hsz0; omega

private theorem stripPrec_eq_self {s : String}
    (hf : ¬ ("fast_".toList <+: s.toList)) (hp : ¬ ("precise_".toList <+: s.toList)) :
    Float.stripPrec s = s := by
  have hnone : ∀ (p : String), ¬ (p.toList <+: s.toList) → (s.dropPrefix? p) = none := fun p hnp => by
    have hs : s.toSlice.startsWith p = false := by
      cases h : s.toSlice.startsWith p
      · rfl
      · exact (hnp (by simpa [String.copy_toSlice] using String.Slice.startsWith_string_iff.mp h)).elim
    simp [String.dropPrefix?, String.Slice.dropPrefix?, String.Slice.skipPrefix?_eq_none_iff.mpr hs]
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
    rw [Concrete.isGeomOrPackFam, stripPrec_eq_self (by decide) (by decide)]; decide

private theorem extract_eq_self {α : Type} (a : Array α) {n : Nat} (h : a.size = n) :
    a.extract 0 n = a := by subst h; exact array_extract_full a

private def fltAirFams : List String :=
  ["fabs", "round", "floor", "ceil", "trunc", "rint", "saturate", "sqrt", "fmin", "fmax",
   "fdim", "fmod", "step", "divide", "fmax3", "fmin3", "fmedian3", "clamp"]

private theorem fltIntr1_ok {name : String} {kf : FKind} {ftz : Bool} {o : Opq}
    (ho : fltIntr1 name kf ftz = some o) :
    (∃ b sfx, name.splitOn "." = ["llvm", b, sfx] ∧
      b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧
      b ≠ "assume" ∧ b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ ([sfx] : List String).head? = some "reduce")) ∨
    (∃ fam sfx, name.splitOn "." = ["air", fam, sfx] ∧ Float.stripPrec fam ∈ fltAirFams) := by
  unfold fltIntr1 at ho; split at ho
  · rename_i b sfx hsp; refine Or.inl ⟨b, sfx, hsp, ?_⟩
    repeat (split at ho; rotate_left)
    all_goals first | (cases ho; done) | (rename_i hb; exact llvm_b_ok (by simp only [Bool.or_eq_true, beq_iff_eq] at hb; simp [List.mem_cons]; grind))
  · rename_i fam sfx hsp; refine Or.inr ⟨fam, sfx, hsp, ?_⟩; dsimp only at ho
    repeat (split at ho; rotate_left)
    all_goals first | (cases ho; done) | (rename_i h1; simp only [Bool.or_eq_true, beq_iff_eq] at h1; simp [fltAirFams]; grind)
  · cases ho

private theorem fltIntr2_ok {name : String} {kf : FKind} {ftz : Bool} {o : Opq}
    (ho : fltIntr2 name kf ftz = some o) :
    (∃ b sfx, name.splitOn "." = ["llvm", b, sfx] ∧
      b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧
      b ≠ "assume" ∧ b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ ([sfx] : List String).head? = some "reduce")) ∨
    (∃ fam sfx, name.splitOn "." = ["air", fam, sfx] ∧ Float.stripPrec fam ∈ fltAirFams) := by
  unfold fltIntr2 at ho; split at ho
  · rename_i b sfx hsp; refine Or.inl ⟨b, sfx, hsp, ?_⟩
    repeat (split at ho; rotate_left)
    all_goals first | (cases ho; done) | (rename_i hb; exact llvm_b_ok (by simp only [Bool.or_eq_true, beq_iff_eq] at hb; simp_all))
  · rename_i fam sfx hsp; refine Or.inr ⟨fam, sfx, hsp, ?_⟩; dsimp only at ho
    repeat (split at ho; rotate_left)
    all_goals first | (cases ho; done) | (rename_i h1; rw [beq_iff_eq.mp h1]; decide)
  · cases ho

private theorem fltIntr3_ok {name : String} {kf : FKind} {ftz : Bool} {o : Opq}
    (ho : fltIntr3 name kf ftz = some o) :
    ∃ fam sfx, name.splitOn "." = ["air", fam, sfx] ∧ Float.stripPrec fam ∈ fltAirFams := by
  unfold fltIntr3 at ho; split at ho
  · rename_i fam sfx hsp; refine ⟨fam, sfx, hsp, ?_⟩; dsimp only at ho
    repeat (split at ho; rotate_left)
    all_goals first | (cases ho; done) | (rename_i h1; rw [beq_iff_eq.mp h1]; decide)
  · cases ho

local syntax "guard_ok " ident term : tactic
local macro_rules
  | `(tactic| guard_ok $h:ident $c:term) => do
    let hk := Lean.mkIdent `hk
    `(tactic| (have $hk : ($c) = true := by cases h0 : ($c) <;> first | rfl | (rw [h0] at $h:ident; cases $h:ident)
               try simp only [Bool.and_eq_true] at $hk:ident))

theorem extPureScalar_vecCallLift {c : Code} {ctx : ThreadCtx} {ety : Ty} {name : String}
    {svs0 : List SV} {pm : Concrete.Priv} {s s' : SS} {sv : SV}
    (h : (extPureScalar c ety name svs0).run s = .ok (sv, s'))
    (hety : (∃ w, ety = .int w) ∨ (∃ kf, ety = .float kf))
    (hnorm : isNormFC name = false) :
    VecCallLift c.L c.ftz ctx name ety svs0 pm := by
  have hres : c.L.resolve ety = ety := by rcases hety with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] <;> rfl
  clear hety
  have hfloat : ∀ {kf}, isFloatTy (c.L.resolve ety) kf = true → ety = .float kf := fun h1 => by
    rw [hres] at h1; cases ety <;> simp [isFloatTy] at h1; exact congrArg Ty.float h1
  have hint : ∀ {w}, isIntTy (c.L.resolve ety) w = true → ety = .int w := fun h1 => by
    rw [hres] at h1; cases ety <;> simp [isIntTy] at h1; exact congrArg Ty.int h1
  have hnv1 : ∀ {x : SV}, ¬ (x matches .vec _) → ∀ y ∈ [x], ¬ (y matches .vec _) := fun hx y hy => by
    simp at hy; subst hy; exact hx
  have hnv2 : ∀ {x y : SV}, ¬ (x matches .vec _) → ¬ (y matches .vec _) → ∀ z ∈ [x, y], ¬ (z matches .vec _) := fun hx hy z hz => by
    simp at hz; rcases hz with rfl | rfl <;> assumption
  have hnv3 : ∀ {x y z : SV}, ¬ (x matches .vec _) → ¬ (y matches .vec _) → ¬ (z matches .vec _) →
      ∀ u ∈ [x, y, z], ¬ (u matches .vec _) := fun hx hy hz u hu => by
    simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
  unfold extPureScalar at h
  split at h
  · rename_i hfma; split at h
    · rename_i kf x k' y k'' z
      guard_ok h (kf == k' && kf == k'' && isFloatTy (c.L.resolve ety) kf)
      have heq := hfloat hk.2; subst heq; unfold isFma at hfma; split at hfma
      · exact llvm_perLane_lift ‹_› (llvm_b_ok (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · exact llvm_perLane_lift ‹_› (llvm_b_ok (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · exact air_perLane_lift ‹_› (let ⟨a, b, c, d, _⟩ := air_fam_plain (fam := "fma") (by decide); ⟨a, b, c, d⟩) (hnv3 (by simp) (by simp) (by simp))
      · cases hfma
    · cases h
  · split at h
    · rename_i left hfun; split at h
      · rename_i w x w' y w'' z
        guard_ok h (w == w' && w == w'' && okW w && isIntTy (c.L.resolve ety) w)
        have heq := hint hk.2; subst heq; obtain ⟨_, hsp⟩ := funnel_split hfun
        cases left <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hsp;
           exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
             (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
             (hnv3 (by simp) (by simp) (by simp)))
      · cases h
    · split at h
      · rename_i hexp; split at h
        · rename_i w x w' y
          guard_ok h (w == w' && okW w && isIntTy (c.L.resolve ety) w)
          have heq := hint hk.2; subst heq; unfold isExpect at hexp; split at hexp
          · exact vec_call_of_expect ‹_› rfl (hnv2 (by simp) (by simp))
          · cases hexp
        · cases h
      · split at h
        · rename_i sg hcl; split at h
          · rename_i w x w1 lo w2 hi
            guard_ok h (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
            have heq := hint hk.2; subst heq; unfold clampOf at hcl; split at hcl
            · exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                (hnv3 (by simp) (by simp) (by simp))
            · cases hcl
          · cases h
        · split at h
          · rename_i sg mx hmm3; split at h
            · rename_i w x w1 y w2 z
              guard_ok h (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
              have heq := hint hk.2; subst heq; unfold minmax3Of at hmm3
              split at hmm3 <;> first | (cases hmm3; done) |
                exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                  (hnv3 (by simp) (by simp) (by simp))
            · cases h
          · split at h
            · rename_i sg habs; split at h
              · rename_i w x
                guard_ok h (okW w && isIntTy (c.L.resolve ety) w)
                have heq := hint hk.2; subst heq; unfold airAbsOf at habs; split at habs
                · exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                    (fun args hasz => by rw [← array_singleton_eq (a := args) (by simpa using hasz)]; simp [Int.V.airIntr]; rfl)
                    (fun args hasz => by rw [← array_singleton_eq (a := args) (by simpa using hasz)]; simp [Int.V.airIntr]; rfl)
                    (hnv1 (by simp))
                · cases habs
              · cases h
            · split at h
              · rename_i sg had; split at h
                · rename_i w x w' y
                  guard_ok h (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                  have heq := hint hk.2; subst heq; unfold absDiffOf at had; split at had
                  · exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                      (hnv2 (by simp) (by simp))
                  · cases had
                · cases h
              · split at h
                · rename_i _ _ _ _ hconv
                  obtain ⟨_, _, hsp, _⟩ := IntObl.convertOf_split hconv
                  unfold extConvertVal at h
                  split at h <;> first | cases h | exact air_convert_lift hsp rfl (hnv1 (by simp))
                · unfold extMoreVal at h; split at h
                  · rename_i sg hmed; split at h
                    · rename_i w x w1 y w2 z
                      guard_ok h (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                      have heq := hint hk.2; subst heq; unfold median3Of at hmed; split at hmed
                      · exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                          (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                          (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                          (hnv3 (by simp) (by simp) (by simp))
                      · cases hmed
                    · cases h
                  · split at h
                    · rename_i hrot; split at h
                      · rename_i w x w' y
                        guard_ok h (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                        have heq := hint hk.2; subst heq; unfold isRotate at hrot; split at hrot
                        · exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                            (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                            (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                            (hnv2 (by simp) (by simp))
                        · cases hrot
                      · cases h
                    · split at h
                      · rename_i hlabs; split at h
                        · rename_i w x p
                          guard_ok h (okW w && isIntTy (c.L.resolve ety) w)
                          have heq := hint hk.2; subst heq; unfold isLlvmAbs at hlabs; split at hlabs
                          · exact vec_call_of_llvm_abs ‹_› rfl (hnv2 (by simp) (by simp))
                          · cases hlabs
                        · cases h
                      · split at h
                        · rename_i sg isAdd hsat; split at h
                          · rename_i w x w' y
                            guard_ok h (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                            have heq := hint hk.2; subst heq; unfold satArithOf at hsat
                            split at hsat <;> first | (cases hsat; done) |
                              exact vec_call_of_pure_llvm ‹_› (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp)) |
                              exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                          · cases h
                        · split at h
                          · rename_i sg rnd hha; split at h
                            · rename_i w x w' y
                              guard_ok h (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                              have heq := hint hk.2; subst heq; unfold haddOf at hha
                              split at hha <;> first | (cases hha; done) |
                                exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                  (hnv2 (by simp) (by simp))
                            · cases h
                          · split at h
                            · rename_i sg isMad hmh; split at h
                              · rename_i w x w' y
                                guard_ok h (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                have heq := hint hk.2; subst heq; unfold mulHiOf at hmh
                                split at hmh <;> first | (cases hmh; done) |
                                  exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (hnv2 (by simp) (by simp))
                              · rename_i w x w1 y w2 z
                                guard_ok h (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                                have heq := hint hk.2; subst heq; unfold mulHiOf at hmh
                                split at hmh <;> first | (cases hmh; done) |
                                  exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (hnv3 (by simp) (by simp) (by simp))
                              · cases h
                            · split at h
                              · rename_i hnf; rw [hnorm] at hnf; cases hnf
                              · unfold extTailVal at h; split at h
                                · rename_i sg mx w x w' y hmm
                                  guard_ok h (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                  have heq := hint hk.2; subst heq; unfold minmaxOf at hmm
                                  split at hmm <;> first | (cases hmm; done) |
                                    exact vec_call_of_pure_llvm ‹_› (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp)) |
                                    exact vec_call_of_pure_air_sg ‹_› (air_fam_plain (by decide))
                                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                · rename_i kf x
                                  cases ho : fltIntr1 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some _ =>
                                    rw [ho] at h; guard_ok h (isFloatTy (c.L.resolve ety) kf)
                                    have heq := hfloat hk; subst heq
                                    rcases fltIntr1_ok ho with ⟨_, _, hsp, hb⟩ | ⟨_, _, hsp, hmem⟩
                                    · exact llvm_perLane_lift hsp hb (hnv1 (by simp))
                                    · exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv1 (by simp))
                                · rename_i kf x k' y
                                  cases ho : fltIntr2 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some _ =>
                                    rw [ho] at h; guard_ok h (kf == k' && isFloatTy (c.L.resolve ety) kf)
                                    have heq := hfloat hk.2; subst heq
                                    rcases fltIntr2_ok ho with ⟨_, _, hsp, hb⟩ | ⟨_, _, hsp, hmem⟩
                                    · exact llvm_perLane_lift hsp hb (hnv2 (by simp) (by simp))
                                    · exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv2 (by simp) (by simp))
                                · rename_i kf x k1 y k2 z
                                  cases ho : fltIntr3 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some _ =>
                                    rw [ho] at h; guard_ok h (kf == k1 && kf == k2 && isFloatTy (c.L.resolve ety) kf)
                                    have heq := hfloat hk.2; subst heq
                                    obtain ⟨_, _, hsp, hmem⟩ := fltIntr3_ok ho
                                    exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv3 (by simp) (by simp) (by simp))
                                · cases h

end Sim

end AIRLean.Prove
