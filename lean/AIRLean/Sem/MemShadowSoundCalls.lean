import AIRLean.Sem.MemShadowSoundCore

namespace AIRLean.Sem.MemShadowSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.MonitorSound AIRLean.Sem.ShadowSound AIRLean.Sem.CollSh

/-! ## Memory-writing calls (`callWrites`) -/

private instance : LawfulBEq AId where
  eq_of_beq {a b} h := by cases a; cases b; exact congrArg AId.mk (beq_iff_eq.1 h)
  rfl {a} := by cases a with | mk n => exact (beq_iff_eq (a := n) (b := n)).2 rfl

private instance : LawfulHashable AId where
  hash_eq {_ _} h := congrArg hash (eq_of_beq h)

/-- Every byte modified within an allocation's logical size `c.size` is marked generated or
approximate (`fGen ||| fApx`). -/
def TaintedDiff (ms ms' : MemShs) : Prop :=
  ∀ id c sp c' sp', ms.get? id = some (c, sp) → ms'.get? id = some (c', sp') →
    c'.size = c.size ∧
    ∀ j, j < c.size → c'.byte j ≠ c.byte j → (c'.byte j &&& (fGen ||| fApx) != 0) = true

private abbrev DomPres (a b : MemShs) : Prop :=
  ∀ k c sp, a.get? k = some (c, sp) → ∃ c' sp', b.get? k = some (c', sp')

private abbrev KeepGA (a b : MemShs) : Prop :=
  ∀ k c sp c' sp' j, a.get? k = some (c, sp) → b.get? k = some (c', sp') →
    (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true

private abbrev TdInv (ms cur : MemShs) : Prop :=
  cur.AllFlat ∧ TaintedDiff ms cur ∧ DomPres ms cur ∧ KeepGA ms cur

private theorem memShs_get?_modify (ms : MemShs) (id k : Nat) (f : MemSh × AddrSpace → MemSh × AddrSpace) :
    (ms.modify id f).get? k = if k = id then (ms.get? k).map f else ms.get? k := by
  unfold MemShs.get? MemShs.modify
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_modify]
  by_cases e : k = id
  · subst e; simp
  · have : (({ id := id } : AId) == { id := k }) = false := beq_false_of_ne fun h => e (congrArg AId.id h.symm)
    simp [e, this]

private theorem u8_taint_has_ga (b : UInt8) :
    (((b &&& fBad) ||| (fInit ||| fGen ||| fApx)) &&& (fGen ||| fApx) != 0) = true := by
  rw [bne_iff_ne]; intro hz
  have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 1) hz; simp [fBad, fInit, fGen, fApx] at this

private theorem tdInv_refl {ms : MemShs} (hf : ms.AllFlat) : TdInv ms ms :=
  ⟨hf, fun _ _ _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, fun _ _ h => absurd rfl h⟩,
   fun _ c sp h => ⟨c, sp, h⟩,
   fun _ _ _ _ _ _ h1 h2 hb => by rw [h1] at h2; cases h2; exact hb⟩

private theorem tdInv_trans {a b c : MemShs} (h1 : TdInv a b) (h2 : TdInv b c) : TdInv a c := by
  refine ⟨h2.1, fun id x sp z sp'' ha hc => ?_, fun k x sp ha => ?_, fun k x sp z sp'' j ha hc hb => ?_⟩
  · obtain ⟨y, sp', hmid⟩ := h1.2.2.1 id x sp ha
    obtain ⟨hs1, hd1⟩ := h1.2.1 id x sp y sp' ha hmid
    obtain ⟨hs2, hd2⟩ := h2.2.1 id y sp' z sp'' hmid hc
    refine ⟨hs2.trans hs1, fun j hj hne => ?_⟩
    by_cases hxy : y.byte j = x.byte j
    · exact hd2 j (hs1.symm ▸ hj) (hxy ▸ hne)
    · exact h2.2.2.2 id y sp' z sp'' j hmid hc (hd1 j hj hxy)
  · obtain ⟨y, sp', hmid⟩ := h1.2.2.1 k x sp ha; exact h2.2.2.1 k y sp' hmid
  · obtain ⟨y, sp', hmid⟩ := h1.2.2.1 k x sp ha
    exact h2.2.2.2 k y sp' z sp'' j hmid hc (h1.2.2.2 k x sp y sp' j ha hmid hb)

private theorem tdInv_modify_taint {ms : MemShs} (hf : ms.AllFlat) (id : Nat) (off n : MemSh → Nat) :
    TdInv ms (ms.modify id fun (s, as) => (s.taint (off s) (n s), as)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k c' sp' hk; rw [memShs_get?_modify] at hk
    by_cases e : k = id
    · subst e; rw [ite_eq_left rfl] at hk
      cases hm : ms.get? k with
      | none => rw [hm] at hk; cases hk
      | some p => rw [hm] at hk; cases hk; exact (memSh_taint_byte (hf k p.1 p.2 hm) _ _).1
    · rw [ite_eq_right e] at hk; exact hf k c' sp' hk
  · intro k c sp c' sp' h1 h2; rw [memShs_get?_modify] at h2
    by_cases e : k = id
    · subst e; rw [ite_eq_left rfl, h1] at h2; cases h2
      obtain ⟨_, hszt, _, hbt⟩ := memSh_taint_byte (hf k c sp h1) (off c) (n c)
      refine ⟨hszt, fun j _ hne => ?_⟩
      rw [hbt j] at hne ⊢; split at hne
      · next hr => rw [ite_eq_left hr]; exact u8_taint_has_ga _
      · exact absurd rfl hne
    · rw [ite_eq_right e, h1] at h2; cases h2; exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩
  · intro k c sp hk; rw [memShs_get?_modify]
    by_cases e : k = id
    · subst e; rw [ite_eq_left rfl, hk]; exact ⟨_, sp, rfl⟩
    · rw [ite_eq_right e]; exact ⟨c, sp, hk⟩
  · intro k c sp c' sp' j h1 h2 hb; rw [memShs_get?_modify] at h2
    by_cases e : k = id
    · subst e; rw [ite_eq_left rfl, h1] at h2; cases h2
      rw [(memSh_taint_byte (hf k c sp h1) (off c) (n c)).2.2.2 j]; split; exact u8_taint_has_ga _; exact hb
    · rw [ite_eq_right e, h1] at h2; cases h2; exact hb

private theorem taintWhole_sound {ms : MemShs} (hf : ms.AllFlat) (id : Nat) : TdInv ms (taintWhole ms id).1 := by
  unfold taintWhole; cases ms.get? id with
  | none => exact tdInv_refl hf
  | some p => dsimp only; split; exact tdInv_refl hf; exact tdInv_modify_taint hf id (fun _ => 0) MemSh.size

private theorem taintEverything_sound {ms : MemShs} (hf : ms.AllFlat) : TdInv ms (taintEverything ms) := by
  unfold taintEverything; rw [← Array.foldl_toList]
  have hfold : ∀ (l : List Nat) (acc : MemShs), TdInv ms acc →
      TdInv ms (l.foldl (fun acc id => acc.modify id fun (s, as) => (s.taintAll, as)) acc) := by
    intro l; induction l with
    | nil => exact fun _ h => h
    | cons id0 l ih => exact fun acc h => ih _ (tdInv_trans h (tdInv_modify_taint h.1 id0 (fun _ => 0) MemSh.size))
  exact hfold _ ms (tdInv_refl hf)

private theorem taintRoots_sound {σ : Type} (env : Env σ) (regs : Array Val) (sh : Array Shd)
    {ms : MemShs} (hf : ms.AllFlat) (roots : Option (Array Root)) :
    TaintedDiff ms (taintRoots env regs sh ms roots).1 := by
  unfold taintRoots
  cases roots with
  | none => exact (taintEverything_sound hf).2.1
  | some rs =>
    dsimp only; rw [← Array.forIn_toList]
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
    have hstep : ∀ (xs : List Root) (cur : MemShs) (l : UInt8), TdInv ms cur →
        let s := forIn (m := Id) xs (none, cur, l) step
        TaintedDiff ms (match s.1 with | some ret => ret | none => (s.2.1, s.2.2)).1 := by
      intro xs; induction xs with
      | nil => exact fun _ _ h => h.2.1
      | cons r xs ih =>
        intro cur l hcur; dsimp only; rw [List.forIn_cons]; simp only [Bind.bind, Pure.pure]
        let vs : Val × Shd := match r with
          | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
          | .global g => ((env.global? g).getD unset, .exact)
        have hst : step r (none, cur, l) =
            match ptrOf? vs.1 with
            | some q =>
              if vs.2.isExact then ForInStep.yield (none, (taintWhole cur q.alloc).1, max l (taintWhole cur q.alloc).2)
              else ForInStep.done (some (taintEverything cur, (2 : UInt8)), cur, l)
            | none => ForInStep.done (some (taintEverything cur, (2 : UInt8)), cur, l) := rfl
        rw [hst]
        cases hptr : ptrOf? vs.1 with
        | none => exact (tdInv_trans hcur (taintEverything_sound hcur.1)).2.1
        | some q =>
          dsimp only
          by_cases he : vs.2.isExact = true
          · simp only [he, ↓reduceIte]; exact ih _ _ (tdInv_trans hcur (taintWhole_sound hcur.1 q.alloc))
          · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact (tdInv_trans hcur (taintEverything_sound hcur.1)).2.1
    have h := hstep rs.toList ms 0 (tdInv_refl hf)
    dsimp only [Id.run, Bind.bind, Pure.pure] at h ⊢
    have hcongr : ∀ {β : Type} (l : List Root) (init : β) (f g : Root → β → Id (ForInStep β)),
        (∀ a b, f a b = g a b) → forIn l init f = forIn l init g := fun _ _ _ _ hfg => by congr; funext a b; exact hfg a b
    rw [hcongr rs.toList (none, ms, (0 : UInt8)) _ step (fun r _ => by cases r <;> rfl)]
    cases hret : (forIn (m := Id) rs.toList (none, ms, (0 : UInt8)) step).1 <;> (simp only [hret] at h ⊢; exact h)

private theorem copyBytes_sound (src : MemSh) (o1 : Nat) (dst : MemSh) (o2 n : Nat) (hf : dst.Flat) :
    (copyBytes src o1 dst o2 n).Flat ∧ (copyBytes src o1 dst o2 n).size = dst.size ∧
    (copyBytes src o1 dst o2 n).st.size = dst.st.size ∧
    ∀ j, ¬ (o2 ≤ j ∧ j < o2 + n) → (copyBytes src o1 dst o2 n).byte j = dst.byte j := by
  let step : Std.HashMap Nat Bad × MemSh → Nat → Std.HashMap Nat Bad × MemSh := fun (bads, d) i =>
    let (a, b) := (o1 + i, o2 + i); let x := src.byte a
    let bads := match src.bads.get? a with
      | some y => if x &&& fBad != 0 then bads.insert b y else bads.erase b
      | none => bads.erase b
    (bads, d.setRange b (b + 1) 0 x)
  suffices ∀ (k : Nat) (st : Std.HashMap Nat Bad × MemSh), st.2.Flat →
      let res := ((List.range' k (n - k)).foldl step st).2
      res.Flat ∧ res.size = st.2.size ∧ res.st.size = st.2.st.size ∧
      ∀ j, ¬ (o2 + k ≤ j ∧ j < o2 + n) → res.byte j = st.2.byte j by
    have h0 := this 0 (dst.bads, { dst with bads := {} }) hf
    have hcopy : copyBytes src o1 dst o2 n =
        let p := (List.range' 0 n).foldl step (dst.bads, { dst with bads := {} }); { p.2 with bads := p.1 } := by
      unfold copyBytes; dsimp only [Id.run, Bind.bind, Pure.pure]
      exact congrArg (fun p : Std.HashMap Nat Bad × MemSh => { p.2 with bads := p.1 })
        (forIn_range_eq_foldl n (dst.bads, { dst with bads := {} }) step)
    rw [hcopy]; dsimp only at h0 ⊢; simp only [Nat.sub_zero, Nat.add_zero] at h0
    refine ⟨h0.1, h0.2.1, h0.2.2.1, fun j hj => ?_⟩
    have hb := h0.2.2.2 j hj; simpa [MemSh.byte, h0.1.1, h0.1.2.1, hf.1, hf.2.1] using hb
  intro k; induction hm : n - k generalizing k with
  | zero => intro st hd; simp [List.range', hd]
  | succ m ih =>
    intro st hd; rw [List.range'_succ, List.foldl_cons]
    have hsr := memSh_setRange_flat hd (o2 + k) (o2 + k + 1) 0 (src.byte (o1 + k))
    have hrec := ih (k + 1) (by omega) (step st k) hsr.1
    refine ⟨hrec.1, hrec.2.1.trans hsr.2.1, hrec.2.2.1.trans hsr.2.2.1, fun j hj => ?_⟩
    rw [hrec.2.2.2 j (by omega)]
    have hb := hsr.2.2.2.2 j; simp only [step, MemSh.byte, hsr.1.1, hsr.1.2.1, hd.1, hd.2.1] at hb ⊢
    rw [hb, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

private theorem modify_pre_taint_diff {ms : MemShs} (hf : ms.AllFlat) (id off n : Nat) (pre : MemSh → MemSh)
    (hpre : ∀ c, c.Flat → (pre c).Flat ∧ (pre c).size = c.size ∧ (pre c).st.size = c.st.size ∧
      ∀ j, ¬ (off ≤ j ∧ j < off + n) → (pre c).byte j = c.byte j) :
    TaintedDiff ms (ms.modify id fun (c, sp) => ((pre c).taint off n, sp)) := by
  intro k c sp c' sp' h1 h2; rw [memShs_get?_modify] at h2
  by_cases e : k = id
  · subst e; rw [ite_eq_left rfl, h1] at h2; cases h2
    have hfc := hf k c sp h1
    obtain ⟨hfp, hszp, hstp, hbp⟩ := hpre c hfc
    obtain ⟨_, hszt, _, hbt⟩ := memSh_taint_byte hfp off n
    refine ⟨hszt.trans hszp, fun j _ hne => ?_⟩
    rw [hbt j, hszp, hstp] at hne ⊢
    by_cases hcond : min off c.size ≤ j ∧ j < min (min off c.size + min n (c.size - min off c.size)) c.st.size
    · rw [ite_eq_left hcond]; exact u8_taint_has_ga _
    · rw [ite_eq_right hcond] at hne
      by_cases hr : off ≤ j ∧ j < off + n
      · have hjs : ¬ j < c.st.size := by omega
        rw [memSh_byte_flat hfp, byteAt_eq, dite_eq_right_iff.2 (fun h => absurd h (by omega)),
            memSh_byte_flat hfc, byteAt_eq, dite_eq_right_iff.2 (fun h => absurd h hjs)] at hne
        exact absurd rfl hne
      · exact absurd (hbp j hr) hne
  · rw [ite_eq_right e, h1] at h2; cases h2; exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩

private theorem modify_store_taint_diff {ms : MemShs} (hf : ms.AllFlat) (id off n : Nat) (s : Sh) :
    TaintedDiff ms (ms.modify id fun (c, sp) => ((c.store off n s).taint off n, sp)) :=
  modify_pre_taint_diff hf id off n (fun c => c.store off n s) fun c hfc =>
    let ⟨h1, h2, h3, h4⟩ := memSh_store_byte hfc off n s
    ⟨h1, h2, h3, fun j hr => by rw [h4 j, ite_eq_right (by omega)]⟩

private theorem prefix_disjoint {s p1 p2 : List Char} (k : Nat)
    (h1 : p1 <+: s) (h2 : p2 <+: s) (hk1 : k < p1.length) (hk2 : k < p2.length)
    (hne : p1[k]? ≠ p2[k]?) : False := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  exact hne ((List.getElem?_append_left hk1).symm.trans
    ((congrArg (·[k]?) (ht1.trans ht2.symm)).trans (List.getElem?_append_left hk2)))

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
        rw [hp] at hc; simp only [bind, Option.bind] at hc
        cases hg : ms.get? q'.alloc with
        | none => rw [hg] at hc; cases hc
        | some cs =>
          rw [hg] at hc; dsimp only at hc; split at hc
          · cases hc
          · cases hc; exact hmod q cs.1 cs.2 hg (by omega)

/-- Soundness of `Monitor.callWrites`: under path taint (`pa.high = true`) or `air.sincos`,
every byte modified within an allocation's size is marked generated/approximate (`fGen ||| fApx`),
so no subsequent load overlapping it can have exact bits. -/
theorem callWrites_sound {σ : Type} (env : Env σ) (mf : MFn) (regs : Array Val) (sh : Array Shd)
    (pa : Path) (name : String) (args : Array Opnd) {ms : MemShs} (hf : ms.AllFlat)
    (hcond : pa.high = true ∨ isSincos name = true) :
    TaintedDiff ms (callWrites env mf regs sh pa name args ms).1 := by
  have not_sincos_0 : ∀ {p : String}, name.startsWith p = true →
      0 < p.toList.length → p.toList[0]? ≠ "air.sincos.".toList[0]? → pa.high = true :=
    fun hp hpos hne => hcond.elim id fun hs => by
      exfalso; unfold isSincos at hs
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, String.startsWith_string_iff] at hs
      have hp' := String.startsWith_string_iff.1 hp
      rcases hs with h1 | h1 | h1 <;> exact prefix_disjoint 0 hp' h1 hpos (by decide) hne
  unfold callWrites; dsimp only
  split
  · next hmem =>
    have hpa : pa.high = true := not_sincos_0 hmem (by decide) (by decide)
    split
    · next n _ =>
      let sa1 := (shOf sh (args.getD 1 (.const unset))).summary
      let ex2 := (shOf sh (args.getD 2 (.const unset))).summary.isExact &&
        (shOf sh (args.getD 2 (.const unset))).summary.bad.isNone
      exact write_taint_helper env mf regs sh hf args 0 ex2
        (fun q c =>
          let c := c.store q.off.toNat n (if sa1.bad.isSome then { lvl := .both } else sa1)
          if pa.high then c.taint q.off.toNat n else c)
        (fun q _ _ _ _ => by simp only [hpa, ite_true]; exact modify_store_taint_diff hf q.alloc q.off.toNat n _)
    · exact (taintEverything_sound hf).2.1
  · split
    · next hcp =>
      have hpa : pa.high = true := by
        rw [Bool.or_eq_true] at hcp
        rcases hcp with h | h
        · exact not_sincos_0 h (by decide) (by decide)
        · exact not_sincos_0 h (by decide) (by decide)
      split
      · next n q1 src _ _ _ =>
        let ex1 := (shOf sh (args.getD 1 (.const unset))).summary.isExact &&
          (shOf sh (args.getD 1 (.const unset))).summary.bad.isNone
        let ex2 := (shOf sh (args.getD 2 (.const unset))).summary.isExact &&
          (shOf sh (args.getD 2 (.const unset))).summary.bad.isNone
        exact write_taint_helper env mf regs sh hf args 0 (ex1 && ex2)
          (fun q c => let c := copyBytes src q1.off.toNat c q.off.toNat n; if pa.high then c.taint q.off.toNat n else c)
          (fun q _ _ _ _ => by
            simp only [hpa, ite_true]
            exact modify_pre_taint_diff hf q.alloc q.off.toNat n (fun c => copyBytes src q1.off.toNat c q.off.toNat n)
              (fun c hfc => copyBytes_sound src q1.off.toNat c q.off.toNat n hfc))
      · exact (taintEverything_sound hf).2.1
    · split
      · exact taintRoots_sound env regs sh hf _
      · split
        · next hfr =>
          have hpa : pa.high = true := hcond.elim id fun hs => by
            exfalso; unfold isSincos at hs; unfold isFrexp at hfr
            simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, String.startsWith_string_iff] at hs hfr
            rcases hfr with hfr' | hfr'
            · rcases hs with h1 | h2 | h3
              · exact prefix_disjoint 4 hfr' h1 (by decide) (by decide) (by decide)
              · exact prefix_disjoint 5 hfr' h2 (by decide) (by decide) (by decide)
              · exact prefix_disjoint 4 hfr' h3 (by decide) (by decide) (by decide)
            · rcases hs with h1 | h1 | h1 <;> exact prefix_disjoint 0 hfr' h1 (by decide) (by decide) (by decide)
          let v0 := fetch regs (args.getD 0 (.const unset))
          let n := frexpStoreBytes v0
          let s := if frexpNonNormal v0 then (shOf sh (args.getD 0 (.const unset))).summary.approx else (shOf sh (args.getD 0 (.const unset))).summary
          exact write_taint_helper env mf regs sh hf args 1 true
            (fun q c => let c := c.store q.off.toNat n s; if pa.high then c.taint q.off.toNat n else c)
            (fun q _ _ _ _ => by simp only [hpa, ite_true]; exact modify_store_taint_diff hf q.alloc q.off.toNat n s)
        · split
          · let n := sincosStoreBytes (fetch regs (args.getD 0 (.const unset)))
            let s := (shOf sh (args.getD 0 (.const unset))).summary.approx
            exact write_taint_helper env mf regs sh hf args 1 true
              (fun q c => let c := c.store q.off.toNat n s; if pa.high then c.taint q.off.toNat n else c)
              fun q _ _ _ _ => by
                cases hpa : pa.high
                · simp only [Bool.false_eq_true, ite_false]
                  intro k c sp c' sp' h1 h2; rw [memShs_get?_modify] at h2
                  by_cases e : k = q.alloc
                  · subst e; rw [ite_eq_left rfl, h1] at h2; cases h2
                    obtain ⟨_, hszs, _, hbs⟩ := memSh_store_byte (hf q.alloc c sp h1) q.off.toNat n s
                    refine ⟨hszs, fun j _ hne => ?_⟩; rw [hbs j] at hne ⊢; split at hne
                    · next hr =>
                      simp only [hr, and_self, ite_true, bne_iff_ne]; intro hz
                      have hapx : s.lvl.isApx = true := by
                        dsimp only [s, Sh.approx]; cases (shOf sh (args.getD 0 (.const unset))).summary.lvl <;> rfl
                      unfold storeMask at hz; rw [hapx] at hz
                      have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 2) hz; simp [fInit, fGen, fApx, fBad] at this
                    · exact absurd rfl hne
                  · rw [ite_eq_right e, h1] at h2; cases h2; exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩
                · simp only [ite_true]; exact modify_store_taint_diff hf q.alloc q.off.toNat n s
          · exact (tdInv_refl hf).2.1

end AIRLean.Sem.MemShadowSound
