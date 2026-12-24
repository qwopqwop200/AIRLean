import AIRLean.Sem.MemShadowSoundCore

namespace AIRLean.Sem.MemShadowSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.MonitorSound AIRLean.Sem.ShadowSound AIRLean.Sem.CollSh

/-! ## Memory-writing calls (`callWrites`) -/

private instance : LawfulBEq AId where
  eq_of_beq {a b} h := by
    cases a with
    | mk n1 =>
      cases b with
      | mk n2 =>
        have h' : (n1 == n2) = true := h
        rw [beq_iff_eq] at h'; subst h'; rfl
  rfl {a} := by
    cases a with
    | mk n => exact beq_self_eq_true n

private instance : LawfulHashable AId where
  hash_eq {a b} h := by
    have : a = b := eq_of_beq h
    subst this; rfl

/-- Every byte modified within an allocation's logical size `c.size` is marked generated or
approximate (`fGen ||| fApx`). -/
def TaintedDiff (ms ms' : MemShs) : Prop :=
  ∀ id c sp c' sp', ms.get? id = some (c, sp) → ms'.get? id = some (c', sp') →
    c'.size = c.size ∧
    ∀ j, j < c.size → c'.byte j ≠ c.byte j → (c'.byte j &&& (fGen ||| fApx) != 0) = true

private theorem taintedDiff_refl (ms : MemShs) : TaintedDiff ms ms := by
  intro id c sp c' sp' h1 h2
  rw [h1] at h2; injection h2 with h'; injection h' with hc _
  subst hc; exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩

private theorem taintedDiff_trans {a b c : MemShs}
    (h1 : TaintedDiff a b) (h2 : TaintedDiff b c)
    (hpres : ∀ id x sp, a.get? id = some (x, sp) → ∃ y sp', b.get? id = some (y, sp'))
    (hkeep : ∀ id x sp y sp' j, b.get? id = some (x, sp) → c.get? id = some (y, sp') →
      j < x.size → (x.byte j &&& (fGen ||| fApx) != 0) = true →
      (y.byte j &&& (fGen ||| fApx) != 0) = true) :
    TaintedDiff a c := by
  intro id x sp z sp'' ha hc
  obtain ⟨y, sp', hb⟩ := hpres id x sp ha
  obtain ⟨hsz1, hd1⟩ := h1 id x sp y sp' ha hb
  obtain ⟨hsz2, hd2⟩ := h2 id y sp' z sp'' hb hc
  refine ⟨hsz2.trans hsz1, fun j hj hne => ?_⟩
  by_cases hxy : y.byte j = x.byte j
  · exact hd2 j (hsz1.symm ▸ hj) (hxy ▸ hne)
  · exact hkeep id y sp' z sp'' j hb hc (hsz1.symm ▸ hj) (hd1 j hj hxy)

private theorem memShs_get?_modify (ms : MemShs) (id k : Nat) (f : MemSh × AddrSpace → MemSh × AddrSpace) :
    (ms.modify id f).get? k = if k = id then (ms.get? k).map f else ms.get? k := by
  unfold MemShs.get? MemShs.modify
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_modify]
  by_cases e : k = id
  · subst e; simp
  · have hne : (({ id := id } : AId) == { id := k }) = false := by
      change (id == k) = false; exact beq_false_of_ne (Ne.symm e)
    simp [e, hne]

private theorem memShs_get?_insert (ms : MemShs) (id k : Nat) (v : MemSh × AddrSpace) :
    (ms.insert id v).get? k = if k = id then some v else ms.get? k := by
  unfold MemShs.get? MemShs.insert
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  by_cases e : k = id
  · subst e; simp
  · have hne : (({ id := id } : AId) == { id := k }) = false := by
      change (id == k) = false; exact beq_false_of_ne (Ne.symm e)
    simp [e, hne]

private theorem u8_taint_has_ga (b : UInt8) :
    (((b &&& fBad) ||| (fInit ||| fGen ||| fApx)) &&& (fGen ||| fApx) != 0) = true := by
  rw [bne_iff_ne]
  intro hz
  have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 1) hz
  simp [fBad, fInit, fGen, fApx] at this

private theorem taintWhole_sound {ms : MemShs} (hf : ms.AllFlat) (id : Nat) :
    (taintWhole ms id).1.AllFlat ∧ TaintedDiff ms (taintWhole ms id).1 ∧
    (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', (taintWhole ms id).1.get? k = some (c', sp')) ∧
    (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → (taintWhole ms id).1.get? k = some (c', sp') →
      (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) := by
  unfold taintWhole
  cases hg : ms.get? id with
  | none =>
    simp only [hg]
    exact ⟨hf, taintedDiff_refl ms, fun k c sp h => ⟨c, sp, h⟩, fun k c sp c' sp' j h1 h2 hb => by
      rw [h1] at h2; injection h2 with h'; injection h' with hc _; subst hc; exact hb⟩
  | some p =>
    obtain ⟨c0, sp0⟩ := p
    simp only [hg]
    split
    · exact ⟨hf, taintedDiff_refl ms, fun k c sp h => ⟨c, sp, h⟩, fun k c sp c' sp' j h1 h2 hb => by
        rw [h1] at h2; injection h2 with h'; injection h' with hc _; subst hc; exact hb⟩
    · have hfc0 := hf id c0 sp0 hg
      obtain ⟨hft, hszt, _, hbt⟩ := memSh_taint_byte hfc0 0 c0.size
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k c' sp' hk
        rw [memShs_get?_modify] at hk
        by_cases e : k = id
        · subst e; rw [ite_eq_left rfl, hg] at hk
          injection hk with h'; injection h' with hc _; subst hc; exact hft
        · rw [ite_eq_right e] at hk; exact hf k c' sp' hk
      · intro k c sp c' sp' h1 h2
        rw [memShs_get?_modify] at h2
        by_cases e : k = id
        · subst e; rw [ite_eq_left rfl, h1] at h2
          injection h2 with h'; injection h' with hc _; subst hc
          rw [hg] at h1; injection h1 with h1'; injection h1' with hc0 _; subst hc0
          refine ⟨hszt, fun j hj hne => ?_⟩
          rw [MemSh.taintAll, hbt j] at hne ⊢
          split at hne
          · next hr => rw [ite_eq_left hr]; exact u8_taint_has_ga _
          · exact absurd rfl hne
        · rw [ite_eq_right e, h1] at h2
          injection h2 with h'; injection h' with hc _; subst hc
          exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩
      · intro k c sp hk
        rw [memShs_get?_modify]
        by_cases e : k = id
        · subst e; rw [ite_eq_left rfl, hk]; exact ⟨c.taintAll, sp, rfl⟩
        · rw [ite_eq_right e]; exact ⟨c, sp, hk⟩
      · intro k c sp c' sp' j h1 h2 hb
        rw [memShs_get?_modify] at h2
        by_cases e : k = id
        · subst e; rw [ite_eq_left rfl, h1] at h2
          injection h2 with h'; injection h' with hc _; subst hc
          rw [hg] at h1; injection h1 with h1'; injection h1' with hc0 _; subst hc0
          rw [MemSh.taintAll, hbt j]
          split
          · exact u8_taint_has_ga _
          · exact hb
        · rw [ite_eq_right e, h1] at h2
          injection h2 with h'; injection h' with hc _; subst hc; exact hb

private theorem taintEverything_sound {ms : MemShs} (hf : ms.AllFlat) :
    (taintEverything ms).AllFlat ∧ TaintedDiff ms (taintEverything ms) ∧
    (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', (taintEverything ms).get? k = some (c', sp')) ∧
    (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → (taintEverything ms).get? k = some (c', sp') →
      (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) := by
  unfold taintEverything
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Nat) (acc : MemShs),
      acc.AllFlat → TaintedDiff ms acc →
      (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', acc.get? k = some (c', sp')) →
      (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → acc.get? k = some (c', sp') →
        (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) →
      let res := l.foldl (fun acc id => acc.modify id fun (s, as) => (s.taintAll, as)) acc
      res.AllFlat ∧ TaintedDiff ms res ∧
      (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', res.get? k = some (c', sp')) ∧
      (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → res.get? k = some (c', sp') →
        (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) by
    apply this _ ms hf (taintedDiff_refl ms) (fun k c sp h => ⟨c, sp, h⟩)
    intro k c sp c' sp' j h1 h2 hb
    rw [h1] at h2; injection h2 with h'; injection h' with hc _; subst hc; exact hb
  intro l
  induction l with
  | nil => intro acc h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  | cons id0 l ih =>
    intro acc h1 h2 h3 h4
    simp only [List.foldl_cons]
    apply ih (acc.modify id0 fun (s, as) => (s.taintAll, as))
    · intro k c' sp' hk
      rw [memShs_get?_modify] at hk
      by_cases e : k = id0
      · subst e; rw [ite_eq_left rfl] at hk
        cases hm : acc.get? k with
        | none => rw [hm] at hk; cases hk
        | some p =>
          rw [hm] at hk; injection hk with h'; injection h' with hc _; subst hc
          exact (memSh_taint_byte (h1 k p.1 p.2 hm) 0 p.1.size).1
      · rw [ite_eq_right e] at hk; exact h1 k c' sp' hk
    · intro k c sp c' sp' ha hb
      rw [memShs_get?_modify] at hb
      by_cases e : k = id0
      · subst e; rw [ite_eq_left rfl] at hb
        cases hm : acc.get? k with
        | none => rw [hm] at hb; cases hb
        | some p =>
          rw [hm] at hb; injection hb with h'; injection h' with hc _; subst hc
          obtain ⟨hsz1, htd1⟩ := h2 k c sp p.1 p.2 ha hm
          obtain ⟨_, hszt, _, hbt⟩ := memSh_taint_byte (h1 k p.1 p.2 hm) 0 p.1.size
          refine ⟨hszt.trans hsz1, fun j hj hne => ?_⟩
          rw [MemSh.taintAll, hbt j] at hne ⊢
          split at hne
          · next hr => rw [ite_eq_left hr]; exact u8_taint_has_ga _
          · next hr =>
            rw [ite_eq_right hr]
            exact htd1 j hj hne
      · rw [ite_eq_right e] at hb; exact h2 k c sp c' sp' ha hb
    · intro k c sp hk
      rw [memShs_get?_modify]
      by_cases e : k = id0
      · subst e; rw [ite_eq_left rfl]
        obtain ⟨c', sp', hm⟩ := h3 k c sp hk
        rw [hm]; exact ⟨c'.taintAll, sp', rfl⟩
      · rw [ite_eq_right e]; exact h3 k c sp hk
    · intro k c sp c' sp' j ha hb hga
      rw [memShs_get?_modify] at hb
      by_cases e : k = id0
      · subst e; rw [ite_eq_left rfl] at hb
        cases hm : acc.get? k with
        | none => rw [hm] at hb; cases hb
        | some p =>
          rw [hm] at hb; injection hb with h'; injection h' with hc _; subst hc
          obtain ⟨_, _, _, hbt⟩ := memSh_taint_byte (h1 k p.1 p.2 hm) 0 p.1.size
          rw [MemSh.taintAll, hbt j]
          split
          · exact u8_taint_has_ga _
          · exact h4 k c sp p.1 p.2 j ha hm hga
      · rw [ite_eq_right e] at hb; exact h4 k c sp c' sp' j ha hb hga

private theorem taintRoots_sound {σ : Type} (env : Env σ) (regs : Array Val) (sh : Array Shd)
    {ms : MemShs} (hf : ms.AllFlat) (roots : Option (Array Root)) :
    TaintedDiff ms (taintRoots env regs sh ms roots).1 := by
  unfold taintRoots
  cases roots with
  | none => exact (taintEverything_sound hf).2.1
  | some rs =>
    dsimp only
    rw [← Array.forIn_toList]
    let step : Root → Option (MemShs × UInt8) × MemShs × UInt8 →
        Id (ForInStep (Option (MemShs × UInt8) × MemShs × UInt8)) :=
      fun r __s =>
        match ptrOf? (match r with
          | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
          | .global g => ((env.global? g).getD unset, .exact)).1 with
        | some q =>
          if (match r with
              | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
              | .global g => ((env.global? g).getD unset, .exact)).2.isExact then
            ForInStep.yield (none, (taintWhole __s.2.1 q.alloc).1, max __s.2.2 (taintWhole __s.2.1 q.alloc).2)
          else ForInStep.done (some (taintEverything __s.2.1, 2), __s.2.1, __s.2.2)
        | none => ForInStep.done (some (taintEverything __s.2.1, 2), __s.2.1, __s.2.2)
    suffices ∀ (xs : List Root) (cur : MemShs) (l : UInt8),
        cur.AllFlat → TaintedDiff ms cur →
        (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', cur.get? k = some (c', sp')) →
        (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → cur.get? k = some (c', sp') →
          (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) →
        let __s := forIn (m := Id) xs (none, cur, l) step
        TaintedDiff ms (match __s.1 with | some ret => ret | none => (__s.2.1, __s.2.2)).1 by
      have h := this rs.toList ms 0 hf (taintedDiff_refl ms) (fun k c sp h => ⟨c, sp, h⟩)
        (fun k c sp c' sp' j h1 h2 hb => by rw [h1] at h2; injection h2 with h'; injection h' with hc _; subst hc; exact hb)
      dsimp only [Id.run, Bind.bind, Pure.pure]
      have hcongr : ∀ {β : Type} (l : List Root) (init : β) (f g : Root → β → Id (ForInStep β)),
          (∀ a b, f a b = g a b) → forIn l init f = forIn l init g :=
        fun l init f g hfg => by congr; funext a b; exact hfg a b
      rw [hcongr rs.toList (none, ms, (0 : UInt8)) _ step (fun r __s => by cases r <;> rfl)]
      dsimp only at h
      cases hret : (forIn (m := Id) rs.toList (none, ms, (0 : UInt8)) step).1 <;>
        (simp only [hret] at h ⊢; exact h)
    intro xs
    induction xs with
    | nil => intro cur _ _ hd _ _; exact hd
    | cons r xs ih =>
      intro cur l hfc hd hpres hkeep
      dsimp only
      rw [List.forIn_cons]
      simp only [Bind.bind, Pure.pure]
      let vs : Val × Shd := match r with
        | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
        | .global g => ((env.global? g).getD unset, .exact)
      have hstep : step r (none, cur, l) =
          match ptrOf? vs.1 with
          | some q =>
            if vs.2.isExact then
              ForInStep.yield (none, (taintWhole cur q.alloc).1, max l (taintWhole cur q.alloc).2)
            else ForInStep.done (some (taintEverything cur, (2 : UInt8)), cur, l)
          | none => ForInStep.done (some (taintEverything cur, (2 : UInt8)), cur, l) := rfl
      rw [hstep]
      cases hptr : ptrOf? vs.1 with
      | none =>
        dsimp only
        have hte := taintEverything_sound hfc
        exact taintedDiff_trans hd hte.2.1 hpres (fun k x sp y sp' j h1 h2 _ => hte.2.2.2 k x sp y sp' j h1 h2)
      | some q =>
        dsimp only
        by_cases hex : vs.2.isExact = true
        · simp only [hex, ite_true]
          have htw := taintWhole_sound hfc q.alloc
          exact ih (taintWhole cur q.alloc).1 (max l (taintWhole cur q.alloc).2) htw.1
            (taintedDiff_trans hd htw.2.1 hpres (fun k x sp y sp' j h1 h2 _ => htw.2.2.2 k x sp y sp' j h1 h2))
            (fun k c sp hk => by obtain ⟨c1, sp1, h1⟩ := hpres k c sp hk; exact htw.2.2.1 k c1 sp1 h1)
            (fun k c sp c' sp' j h1 h2 hb => by
              obtain ⟨c1, sp1, h1'⟩ := hpres k c sp h1
              exact htw.2.2.2 k c1 sp1 c' sp' j h1' h2 (hkeep k c sp c1 sp1 j h1 h1' hb))
        · simp only [hex, ite_false]
          have hte := taintEverything_sound hfc
          exact taintedDiff_trans hd hte.2.1 hpres (fun k x sp y sp' j h1 h2 _ => hte.2.2.2 k x sp y sp' j h1 h2)


private theorem copyBytes_sound (src : MemSh) (o1 : Nat) (dst : MemSh) (o2 n : Nat) (hf : dst.Flat) :
    (copyBytes src o1 dst o2 n).Flat ∧ (copyBytes src o1 dst o2 n).size = dst.size ∧
    (copyBytes src o1 dst o2 n).st.size = dst.st.size ∧
    ∀ j, ¬ (o2 ≤ j ∧ j < o2 + n) → (copyBytes src o1 dst o2 n).byte j = dst.byte j := by
  let step : Std.HashMap Nat Bad × MemSh → Nat → Std.HashMap Nat Bad × MemSh := fun (bads, d) i =>
    let (a, b) := (o1 + i, o2 + i)
    let x := src.byte a
    let bads := match src.bads.get? a with
      | some y => if x &&& fBad != 0 then bads.insert b y else bads.erase b
      | none => bads.erase b
    (bads, d.setRange b (b + 1) 0 x)
  suffices ∀ (k : Nat) (st : Std.HashMap Nat Bad × MemSh), st.2.Flat →
      let res := ((List.range' k (n - k)).foldl step st).2
      res.Flat ∧ res.size = st.2.size ∧ res.st.size = st.2.st.size ∧
      ∀ j, ¬ (o2 + k ≤ j ∧ j < o2 + n) → res.byte j = st.2.byte j by
    have h0 := this 0 (dst.bads, { dst with bads := {} }) hf
    have hfor : forIn (m := Id) [:n] (dst.bads, { dst with bads := {} })
        (fun i acc => pure (ForInStep.yield (step acc i))) =
        (List.range' 0 n).foldl step (dst.bads, { dst with bads := {} }) :=
      forIn_range_eq_foldl n (dst.bads, { dst with bads := {} }) step
    have hcopy : copyBytes src o1 dst o2 n =
        let p := (List.range' 0 n).foldl step (dst.bads, { dst with bads := {} })
        { p.2 with bads := p.1 } := by
      unfold copyBytes
      dsimp only [Id.run, Bind.bind, Pure.pure]
      exact congrArg (fun p : Std.HashMap Nat Bad × MemSh => { p.2 with bads := p.1 }) hfor
    rw [hcopy]
    dsimp only at h0 ⊢
    simp only [Nat.sub_zero, Nat.add_zero] at h0
    refine ⟨h0.1, h0.2.1, h0.2.2.1, fun j hj => ?_⟩
    have hb := h0.2.2.2 j hj
    simp only [MemSh.byte, h0.1.1, h0.1.2.1, hf.1, hf.2.1] at hb ⊢
    exact hb
  intro k
  induction hm : n - k generalizing k with
  | zero =>
    intro st hd
    dsimp only
    rw [List.range', List.foldl_nil]
    exact ⟨hd, rfl, rfl, fun _ _ => rfl⟩
  | succ m ih =>
    intro st hd
    rw [List.range'_succ, List.foldl_cons]
    have hsr := memSh_setRange_flat hd (o2 + k) (o2 + k + 1) 0 (src.byte (o1 + k))
    have hd1 : (step st k).2.Flat := hsr.1
    have hrec := ih (k + 1) (by omega) _ hd1
    refine ⟨hrec.1, hrec.2.1.trans hsr.2.1, hrec.2.2.1.trans hsr.2.2.1, fun j hj => ?_⟩
    rw [hrec.2.2.2 j (by omega)]
    have hb := hsr.2.2.2.2 j
    simp only [step, MemSh.byte, hsr.1.1, hsr.1.2.1, hd.1, hd.2.1] at hb ⊢
    rw [hb, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

private theorem modify_store_taint_diff {ms : MemShs} (hf : ms.AllFlat) (id off n : Nat) (s : Sh) :
    TaintedDiff ms (ms.modify id fun (c, sp) => ((c.store off n s).taint off n, sp)) := by
  intro k c sp c' sp' h1 h2
  rw [memShs_get?_modify] at h2
  by_cases e : k = id
  · subst e; rw [ite_eq_left rfl, h1] at h2
    injection h2 with h'; injection h' with hc _; subst hc
    have hfc := hf k c sp h1
    obtain ⟨hfs, hszs, hsts, hbs⟩ := memSh_store_byte hfc off n s
    obtain ⟨hft, hszt, _, hbt⟩ := memSh_taint_byte hfs off n
    refine ⟨hszt.trans hszs, fun j hj hne => ?_⟩
    rw [hbt j, hszs, hsts] at hne ⊢
    by_cases hr : off ≤ j ∧ j < off + n
    · by_cases hjs : j < c.st.size
      · have hcond : min off c.size ≤ j ∧ j < min (min off c.size + min n (c.size - min off c.size)) c.st.size := by omega
        rw [ite_eq_left hcond]; exact u8_taint_has_ga _
      · have hcond1 : ¬ (min off c.size ≤ j ∧ j < min (min off c.size + min n (c.size - min off c.size)) c.st.size) := by omega
        rw [ite_eq_right hcond1, hbs j, ite_eq_right (by omega)] at hne
        exact absurd rfl hne
    · have hcond1 : ¬ (min off c.size ≤ j ∧ j < min (min off c.size + min n (c.size - min off c.size)) c.st.size) := by omega
      rw [ite_eq_right hcond1, hbs j, ite_eq_right (by omega)] at hne
      exact absurd rfl hne
  · rw [ite_eq_right e, h1] at h2
    injection h2 with h'; injection h' with hc _; subst hc
    exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩

private theorem prefix_disjoint {s : List Char} {p1 p2 : List Char} (k : Nat)
    (h1 : p1 <+: s) (h2 : p2 <+: s)
    (hk1 : k < p1.length) (hk2 : k < p2.length)
    (hne : p1[k]? ≠ p2[k]?) : False := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  have h1' : (p1 ++ t1)[k]? = p1[k]? := List.getElem?_append_left hk1
  have h2' : (p2 ++ t2)[k]? = p2[k]? := List.getElem?_append_left hk2
  exact hne (h1'.symm.trans ((congrArg (·[k]?) (ht1.trans ht2.symm)).trans h2'))

private theorem write_taint_helper {σ : Type} (env : Env σ) (mf : MFn) (regs : Array Val) (sh : Array Shd)
    {ms : MemShs} (hf : ms.AllFlat) (args : Array Opnd) (d : Nat) (ex : Bool) (f : Ptr → MemSh → MemSh)
    (hmod : ∀ q c sp, ms.get? q.alloc = some (c, sp) → 0 ≤ q.off →
      TaintedDiff ms (ms.modify q.alloc fun (c, sp) => (f q c, sp))) :
    TaintedDiff ms (if (!(((shOf sh (args.getD d (.const unset))).summary.isExact &&
        (shOf sh (args.getD d (.const unset))).summary.bad.isNone) && ex)) = true then
        taintRoots env regs sh ms (opndRoots mf (args.getD d (.const unset)))
      else match (do
          let q ← ptrOf? (fetch regs (args.getD d (.const unset)))
          let (c, sp) ← ms.get? q.alloc
          if q.off < 0 then none else some (q, c, sp)) with
        | some (q, _, _) => (ms.modify q.alloc fun (c, sp) => (f q c, sp), 0)
        | none => (taintEverything ms, 2)).1 := by
  split
  · exact taintRoots_sound env regs sh hf _
  · cases hc : (do
        let q ← ptrOf? (fetch regs (args.getD d (.const unset)))
        let (c, sp) ← ms.get? q.alloc
        if q.off < 0 then none else some (q, c, sp)) with
    | none => exact (taintEverything_sound hf).2.1
    | some triple =>
      obtain ⟨q, c, sp⟩ := triple
      cases hp : ptrOf? (fetch regs (args.getD d (.const unset))) with
      | none => rw [hp] at hc; cases hc
      | some q' =>
        rw [hp] at hc
        simp only [bind, Option.bind] at hc
        cases hg : ms.get? q'.alloc with
        | none => rw [hg] at hc; cases hc
        | some cs =>
          obtain ⟨c', sp'⟩ := cs
          rw [hg] at hc
          dsimp only at hc
          split at hc
          · cases hc
          · next hge =>
            injection hc with h'; injection h' with hq _
            subst q'
            exact hmod q c' sp' hg (by omega)

/-- Soundness of `Monitor.callWrites`: under path taint (`pa.high = true`) or `air.sincos`,
every byte modified within an allocation's size is marked generated/approximate (`fGen ||| fApx`),
so no subsequent load overlapping it can have exact bits. -/
theorem callWrites_sound {σ : Type} (env : Env σ) (mf : MFn) (regs : Array Val) (sh : Array Shd)
    (pa : Path) (name : String) (args : Array Opnd) {ms : MemShs} (hf : ms.AllFlat)
    (hcond : pa.high = true ∨ isSincos name = true) :
    TaintedDiff ms (callWrites env mf regs sh pa name args ms).1 := by
  unfold callWrites
  dsimp only
  split
  · next hmem =>
    have hpa : pa.high = true := by
      rcases hcond with h | hs
      · exact h
      · exfalso; unfold isSincos at hs
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, String.startsWith_string_iff] at hs
        have hmem' := String.startsWith_string_iff.1 hmem
        rcases hs with h1 | h1 | h1 <;>
          exact prefix_disjoint 0 hmem' h1 (by decide) (by decide) (by decide)
    split
    · next n _ =>
      let sa1 := (shOf sh (args.getD 1 (.const unset))).summary
      let ex2 := (shOf sh (args.getD 2 (.const unset))).summary.isExact &&
        (shOf sh (args.getD 2 (.const unset))).summary.bad.isNone
      exact write_taint_helper env mf regs sh hf args 0 ex2
        (fun q c =>
          let c := c.store q.off.toNat n (if sa1.bad.isSome then { lvl := .both } else sa1)
          if pa.high then c.taint q.off.toNat n else c)
        (fun q _ _ _ _ => by
          simp only [hpa, ite_true]
          exact modify_store_taint_diff hf q.alloc q.off.toNat n _)
    · exact (taintEverything_sound hf).2.1
  · split
    · next hcp =>
      have hpa : pa.high = true := by
        rcases hcond with h | hs
        · exact h
        · exfalso; unfold isSincos at hs
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, String.startsWith_string_iff] at hs
          rw [Bool.or_eq_true] at hcp
          rcases hcp with hcp | hcp <;>
          · have hcp' := String.startsWith_string_iff.1 hcp
            rcases hs with h1 | h1 | h1 <;>
              exact prefix_disjoint 0 hcp' h1 (by decide) (by decide) (by decide)
      split
      · next n q1 src _ _ _ =>
        let ex1 := (shOf sh (args.getD 1 (.const unset))).summary.isExact &&
          (shOf sh (args.getD 1 (.const unset))).summary.bad.isNone
        let ex2 := (shOf sh (args.getD 2 (.const unset))).summary.isExact &&
          (shOf sh (args.getD 2 (.const unset))).summary.bad.isNone
        exact write_taint_helper env mf regs sh hf args 0 (ex1 && ex2)
          (fun q c =>
            let c := copyBytes src q1.off.toNat c q.off.toNat n
            if pa.high then c.taint q.off.toNat n else c)
          (fun q _ _ _ _ => by
            simp only [hpa, ite_true]
            intro k c sp c' sp' h1 h2
            rw [memShs_get?_modify] at h2
            by_cases e : k = q.alloc
            · subst e; simp only [ite_true] at h2; rw [h1] at h2
              injection h2 with h'; injection h' with hc _; subst hc
              have hfc := hf q.alloc c sp h1
              obtain ⟨hfcp, hszcp, hstcp, hbcp⟩ := copyBytes_sound src q1.off.toNat c q.off.toNat n hfc
              obtain ⟨hft, hszt, _, hbt⟩ := memSh_taint_byte hfcp q.off.toNat n
              refine ⟨hszt.trans hszcp, fun j hj hne => ?_⟩
              rw [hbt j, hszcp, hstcp] at hne ⊢
              by_cases hr : q.off.toNat ≤ j ∧ j < q.off.toNat + n
              · by_cases hjs : j < c.st.size
                · have hc1 : min q.off.toNat c.size ≤ j ∧
                      j < min (min q.off.toNat c.size + min n (c.size - min q.off.toNat c.size)) c.st.size := by omega
                  simp only [hc1, and_self, ite_true]; exact u8_taint_has_ga _
                · have hc1 : ¬ (min q.off.toNat c.size ≤ j ∧
                      j < min (min q.off.toNat c.size + min n (c.size - min q.off.toNat c.size)) c.st.size) := by omega
                  simp only [hc1, ite_false] at hne
                  rw [memSh_byte_flat hfcp, byteAt_eq, dite_eq_right_iff.2 (fun h => absurd h (by omega)),
                    memSh_byte_flat hfc, byteAt_eq, dite_eq_right_iff.2 (fun h => absurd h hjs)] at hne
                  exact absurd rfl hne
              · have hc1 : ¬ (min q.off.toNat c.size ≤ j ∧
                    j < min (min q.off.toNat c.size + min n (c.size - min q.off.toNat c.size)) c.st.size) := by omega
                simp only [hc1, ite_false] at hne
                rw [hbcp j hr] at hne
                exact absurd rfl hne
            · simp only [e, ite_false] at h2; rw [h1] at h2
              injection h2 with h'; injection h' with hc _; subst hc
              exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩)
      · exact (taintEverything_sound hf).2.1
    · split
      · exact taintRoots_sound env regs sh hf _
      · split
        · next hfr =>
          have hpa : pa.high = true := by
            rcases hcond with h | hs
            · exact h
            · exfalso; unfold isSincos at hs; unfold isFrexp at hfr
              simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, String.startsWith_string_iff] at hs hfr
              rcases hfr with hfr' | hfr'
              · rcases hs with h1 | h2 | h3
                · exact prefix_disjoint 4 hfr' h1 (by decide) (by decide) (by decide)
                · exact prefix_disjoint 5 hfr' h2 (by decide) (by decide) (by decide)
                · exact prefix_disjoint 4 hfr' h3 (by decide) (by decide) (by decide)
              · rcases hs with h1 | h1 | h1 <;>
                  exact prefix_disjoint 0 hfr' h1 (by decide) (by decide) (by decide)
          let v0 := fetch regs (args.getD 0 (.const unset))
          let n := frexpStoreBytes v0
          let s := if frexpNonNormal v0 then (shOf sh (args.getD 0 (.const unset))).summary.approx
            else (shOf sh (args.getD 0 (.const unset))).summary
          exact write_taint_helper env mf regs sh hf args 1 true
            (fun q c =>
              let c := c.store q.off.toNat n s
              if pa.high then c.taint q.off.toNat n else c)
            (fun q _ _ _ _ => by
              simp only [hpa, ite_true]
              exact modify_store_taint_diff hf q.alloc q.off.toNat n _)
        · split
          · let n := sincosStoreBytes (fetch regs (args.getD 0 (.const unset)))
            exact write_taint_helper env mf regs sh hf args 1 true
              (fun q c =>
                let c := c.store q.off.toNat n (shOf sh (args.getD 0 (.const unset))).summary.approx
                if pa.high then c.taint q.off.toNat n else c)
              (fun q _ _ _ _ => by
                cases hpa : pa.high
                · simp only [Bool.false_eq_true, ite_false]
                  intro k c sp c' sp' h1 h2
                  rw [memShs_get?_modify] at h2
                  by_cases e : k = q.alloc
                  · subst e; simp only [ite_true] at h2; rw [h1] at h2
                    injection h2 with h'; injection h' with hc _; subst hc
                    have hfc := hf q.alloc c sp h1
                    obtain ⟨_, hszs, _, hbs⟩ := memSh_store_byte hfc q.off.toNat n ((shOf sh (args.getD 0 (.const unset))).summary.approx)
                    refine ⟨hszs, fun j hj hne => ?_⟩
                    rw [hbs j] at hne ⊢
                    split at hne
                    · next hr =>
                      simp only [hr, and_self, ite_true, bne_iff_ne]
                      intro hz
                      have hapx : ((shOf sh (args.getD 0 (.const unset))).summary.approx).lvl.isApx = true := by
                        unfold Sh.approx; cases (shOf sh (args.getD 0 (.const unset))).summary.lvl <;> rfl
                      unfold storeMask at hz
                      rw [hapx] at hz
                      have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 2) hz
                      simp [fInit, fGen, fApx, fBad] at this
                    · exact absurd rfl hne
                  · simp only [e, ite_false] at h2; rw [h1] at h2
                    injection h2 with h'; injection h' with hc _; subst hc
                    exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩
                · simp only [ite_true]
                  exact modify_store_taint_diff hf q.alloc q.off.toNat n _)
          · exact taintedDiff_refl ms


end AIRLean.Sem.MemShadowSound
