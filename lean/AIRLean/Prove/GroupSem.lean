import AIRLean.Prove.RunSem
import AIRLean.Prove.Launch
import AIRLean.Phases

/-!
# A threadgroup in prove mode: the interpreter's sequential run

`runGroup_sim`: when the symbolic run of a threadgroup (`runGroup`) succeeds and its obligations
hold under consistent node values, the threads it stands for have a sequential run in the sense
of `Phases.SeqRun` (thread after thread in each barrier interval, the race check `SeqDRF`
passing, all at the same barrier or all returned), every byte it reads or writes in bounds
(`SeqRunIn`), ending with every thread returned and the memory the symbolic final bytes
describe. `Phases.phased_seq_det` then makes it the end of every complete execution.
`runGroup_blocks`: a run of one barrier interval (no barrier) splits into consecutive blocks of
threads, each a sequential run of its own on the memory the earlier blocks left: the
threadgroups of a launch without barriers.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases AIRLean.Epoch
open AIRLean.Sem.Group (Loc MTh kstep kernel)

/-- The bytes the solo runs of an interval read or write are in `B`. -/
def StartsIn {σ : Type} (step : σ → Act σ Loc UInt8) (B : Loc → Prop) (S0 : Nat → σ)
    (starts : List (Nat × (Loc → UInt8))) : Prop :=
  ∀ q ∈ starts, ∀ a, Writes step (S0 q.1, q.2) a ∨ Reads step (S0 q.1, q.2) a → B a

/-- `Phases.SeqRun` whose solo runs access only bytes of `B`. -/
inductive SeqRunIn {σ T C R : Type} (B : Loc → Prop) (K : Kernel σ Loc UInt8 Nat T C R Nat) :
    (Nat → σ) → (Loc → UInt8) → Config σ Loc UInt8 Nat → Prop
  | last {S0 : Nat → σ} {m0 M : Loc → UInt8} {starts : List (Nat × (Loc → UInt8))} {S' : Nat → σ} :
      Seq (proj K.step) S0 K.ids m0 starts M → SeqDRF (proj K.step) S0 starts →
      StartsIn (proj K.step) B S0 starts →
      Reach (proj K.step) K.ids (S0, m0) (S', M) → (∀ i ∈ K.ids, K.step (S' i) = .halt) →
      SeqRunIn B K S0 m0 (S', M)
  | next {S0 : Nat → σ} {m0 M : Loc → UInt8} {starts : List (Nat × (Loc → UInt8))} {S' : Nat → σ}
      {t : T} {fin : Config σ Loc UInt8 Nat} :
      Seq (proj K.step) S0 K.ids m0 starts M → SeqDRF (proj K.step) S0 starts →
      StartsIn (proj K.step) B S0 starts →
      Reach (proj K.step) K.ids (S0, m0) (S', M) → (∀ i ∈ K.ids, ∃ n, K.step (S' i) = .bar t n) →
      SeqRunIn B K (barFire K S') M fin → SeqRunIn B K S0 m0 fin

theorem SeqRunIn.seqRun {σ T C R : Type} {B : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R Nat}
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (h : SeqRunIn B K S0 m0 fin) : SeqRun K S0 m0 fin := by
  induction h with
  | last hs hd _ hr hh => exact .last hs hd hr hh
  | next hs hd _ hr hb _ ih => exact .next hs hd hr hb ih

/-! ## Thread starts -/

/-- A constant operand stands for its value. -/
theorem gofVal_ok {v : Val} {sv : SV} (h : SV.ofVal v = some sv) (V : Nat → PBV) :
    SVOK V sv v := by
  cases v with
  | int w b =>
    simp only [SV.ofVal] at h
    split at h
    · cases h
      rename_i hc
      simp only [SVOK, Arg.val, Sem.Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.2.2,
        UInt64.ofNat_toNat]
    · cases h
  | wide _ _ _ => simp only [SV.ofVal] at h; cases h
  | flt k b =>
    simp only [SV.ofVal] at h
    split at h
    · cases h
      rename_i hb
      simp only [SVOK, Arg.val, Sem.Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
        UInt64.ofNat_toNat]
    · cases h
  | ptr as p =>
    obtain ⟨al, o⟩ := p
    simp only [SV.ofVal, offImm] at h
    split at h
    · rename_i hc
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [SVOK, Arg.val, Val.ptr.injEq, Ptr.mk.injEq, true_and]
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have h1 : 0 ≤ o % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
      have h2 : o % (2 ^ 64 : Int) < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
      have h3 : ((o % (2 ^ 64 : Int)).toNat : Int) = o % 2 ^ 64 := Int.toNat_of_nonneg h1
      have h4 : (o % (2 ^ 64 : Int)).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h4]
      split <;> omega
    · cases h
  | poison ty => simp [SV.ofVal] at h; obtain ⟨-, rfl⟩ := h; trivial
  | undef ty =>
    simp only [SV.ofVal] at h
    split at h
    · cases h; trivial
    · cases h
  | vec es => simp [SV.ofVal] at h; obtain ⟨-, rfl⟩ := h; trivial
  | agg es => simp [SV.ofVal] at h; obtain ⟨-, rfl⟩ := h; trivial

theorem mapM_ofVal {f : Val → Except String SV}
    (hf : ∀ v sv, f v = .ok sv → SV.ofVal v = some sv) :
    ∀ (l : List Val) (rs : List SV), l.mapM f = .ok rs →
      rs.length = l.length ∧ ∀ i (h1 : i < rs.length) (h2 : i < l.length), SV.ofVal l[i] = some rs[i]
  | [], rs, h => by
    simp only [List.mapM_nil] at h; cases h; exact ⟨rfl, fun i h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | v :: l, rs, h => by
    simp only [List.mapM_cons] at h
    cases hv : f v with
    | error e => rw [hv] at h; cases h
    | ok sv =>
      rw [hv] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok rs' =>
        rw [hl] at h
        cases h
        obtain ⟨hlen, hall⟩ := mapM_ofVal hf l rs' hl
        refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact hf v sv hv
        | succ i => exact hall i (by simpa using h1) (by simpa using h2)

/-- A thread's start (`symStart`) stands for it. -/
theorem symStart_ok {t : Eval.Thread} {s : STh} (h : symStart t = .ok s) (V : Nat → PBV) {kfi : Nat}
    (hfn : t.fn = kfi) (hst : t.stack = []) (hpc : t.pc = 0) (hsteps : t.steps = 0) :
    ThOK V kfi s t := by
  simp only [symStart, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i rs hm
    cases h
    obtain ⟨hlen, hall⟩ := mapM_ofVal (fun v sv hv => by
      split at hv
      · cases hv; assumption
      · cases hv) _ rs hm
    refine ⟨hpc, hfn, hst, ⟨by simp [hlen], fun i h1 h2 => ?_⟩, by simp [hsteps]⟩
    have := hall i (by simpa using h1) (by simpa using h2)
    simp only [List.getElem_toArray, Array.getElem_toList] at this ⊢
    exact gofVal_ok this V

/-! ## The race check -/

/-- `w'` keeps the entries of `w`. -/
def WExt (w w' : Std.HashMap Loc Nat) : Prop := ∀ l i, w.get? l = some i → w'.get? l = some i

/-- A fold whose steps keep the entries and establish `P` of their element. -/
theorem fold_ext {α ε : Type} (G : Std.HashMap Loc Nat → α → Except ε (Std.HashMap Loc Nat))
    (P : α → Std.HashMap Loc Nat → Prop)
    (hG : ∀ w x w', G w x = .ok w' → WExt w w' ∧ P x w')
    (hP : ∀ x w w', P x w → WExt w w' → P x w') :
    ∀ (xs : List α) w0 w, xs.foldlM G w0 = .ok w → WExt w0 w ∧ ∀ x ∈ xs, P x w
  | [], w0, w, h => by
    simp only [List.foldlM_nil] at h; cases h
    exact ⟨fun _ _ h => h, fun _ h => nomatch h⟩
  | x :: xs, w0, w, h => by
    simp only [List.foldlM_cons] at h
    cases hx : G w0 x with
    | error e => rw [hx] at h; cases h
    | ok w1 =>
      rw [hx] at h
      obtain ⟨e1, p1⟩ := hG w0 x w1 hx
      obtain ⟨e2, p2⟩ := fold_ext G P hG hP xs w1 w h
      refine ⟨fun l i h => e2 l i (e1 l i h), fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hP _ _ _ p1 e2
      · exact p2 y hy

theorem orElse_none {β : Type} {x y : Option β} (h : (x <|> y) = none) : x = none ∧ y = none := by
  cases x <;> simp_all [HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- The race check: no byte one thread writes is written, read or in a gathered region of
another. -/
theorem raceFree_ok {sums : Array TSum} (h : raceFree sums = none) {i j : Nat}
    (hi : i < sums.size) (hj : j < sums.size) (hij : i ≠ j) {a : Loc} (ha : a ∈ sums[i].wset) :
    a ∉ sums[j].wset ∧ a ∉ sums[j].reads ∧ (a.space, a.alloc) ∉ sums[j].regions := by
  simp only [raceFree] at h
  split at h
  · cases h
  · rename_i writer hw
    obtain ⟨-, hall⟩ := fold_ext _ (fun j w => ∀ l ∈ sums[j]!.wset.toList, w.get? l = some j)
      (fun w x w' hx => fold_ext _ (fun l w => w.get? l = some x) (fun w l w' hl => by
        split at hl
        · rename_i i' hi'
          split at hl
          · cases hl
          · cases hl
            rename_i hne
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
            exact ⟨fun _ _ h => h, by rw [hi', hne]⟩
        · rename_i hn
          cases hl
          refine ⟨fun l' i' h' => ?_, by simp⟩
          rw [Std.HashMap.get?_insert]
          split
          · rename_i he; simp only [beq_iff_eq] at he; subst he; rw [hn] at h'; cases h'
          · exact h')
        (fun l w w' h e => e _ _ h) _ w w' hx)
      (fun x w w' h e l hl => e _ _ (h l hl)) _ _ _ hw
    have hwa : ∀ k (hk : k < sums.size), a ∈ sums[k].wset → writer.get? a = some k := by
      intro k hk hak
      have := hall k (List.mem_range.mpr hk) a
      rw [getElem!_pos sums k hk] at this
      exact this (Std.HashSet.mem_toList.mpr hak)
    have hai := hwa i hi ha
    simp only [List.findSome?_eq_none_iff, List.mem_range] at h
    have hj' := h j hj
    rw [getElem!_pos sums j hj] at hj'
    obtain ⟨hr, hg⟩ := orElse_none hj'
    refine ⟨fun hja => hij ?_, fun hra => ?_, fun hga => ?_⟩
    · have := hwa j hj hja; rw [hai] at this; cases this; rfl
    · have := (List.findSome?_eq_none_iff.mp hr) a (Std.HashSet.mem_toList.mpr hra)
      simp only [hai] at this
      split at this
      · cases this
      · rename_i hne; exact hne (bne_iff_ne.mpr hij)
    · have := (List.findSome?_eq_none_iff.mp hg) _ (Array.mem_toList_iff.mpr hga)
      have := (List.findSome?_eq_none_iff.mp this) (a, i)
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rw [← Std.HashMap.get?_eq_getElem?]; exact hai))
      simp [hij] at this

/-! ## Intervals -/

/-- A successful `bind`: both parts succeed. -/
theorem run_bind_ok {α β : Type} {x : DM α} {g : α → DM β} {d d'' : Dag} {b : β}
    (h : (x >>= g).run d = .ok (b, d'')) :
    ∃ a d1, x.run d = .ok (a, d1) ∧ (g a).run d1 = .ok (b, d'') := by
  simp only [StateT.run_bind] at h
  cases hx : x.run d with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- Where a thread stops, as its merged summary says. -/
def GEndOK {M : Type} (V : Nat → PBV) (kfi : Nat) (e : PEnd) (th : STh)
    (x : MTh CTh M) : Prop :=
  match e with
  | .done => ∃ th', x = ⟨.done th', 0, #[]⟩
  | .barrier prio line _ => ∃ th' f, x = ⟨.barrier line prio f th', 0, #[]⟩ ∧ GThOK V kfi th th'
  | .fault _ => False

/-- The footprints of a solo run from `q` are those of summary `ts`, in bounds. -/
def FpOK {σ : Type} (L : Launch) (step : σ → Act σ Loc UInt8) (S0 : Nat → σ) (ts : TSum)
    (q : Nat × (Loc → UInt8)) : Prop :=
  ∀ a, (Writes step (S0 q.1, q.2) a → a ∈ ts.wset) ∧
    (Reads step (S0 q.1, q.2) a → a ∈ ts.reads ∨ (a.space, a.alloc) ∈ ts.regions) ∧
    (Writes step (S0 q.1, q.2) a ∨ Reads step (S0 q.1, q.2) a → InB L a)

/-- What `runInterval` carries: the summaries so far, shared memory, obligations. -/
abbrev IvAcc := Array TSum × Std.HashMap Loc Arg × Array (Arg × String)

section
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {kfi : Nat} {L : Launch}
  {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8}

/-- One thread of an interval (the body of `runInterval`'s fold). -/
def StepF (c : Code) (L : Launch) (init : Loc → DM Arg) (f : IvAcc → STh → DM IvAcc) : Prop :=
  ∀ acc th d r d', (f acc th).run d = .ok (r, d') → ∃ ps dx s,
    (explore c L acc.2.1 init (L.cap + 2) { th }).run d = .ok (ps, dx) ∧
    (merge acc.2.1 init ps).run dx = .ok (s, d') ∧
    r = (acc.1.push s, applyWrites acc.2.1 s.writes, acc.2.2 ++ s.obls)

/-- Threads `l` run one after another from `acc`: thread `i` is model thread `i0 + i` and its
summary is at `acc.1.size + i`. -/
theorem fold_sim (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {f : IvAcc → STh → DM IvAcc} (hf : StepF c L init f) :
    ∀ (l : List STh) (acc : IvAcc) (d : Dag) (r : IvAcc) (d' : Dag),
    (l.foldlM f acc).run d = .ok (r, d') →
    d.Sub d' ∧ (∀ o ∈ acc.2.2, o ∈ r.2.2) ∧ r.1.size = acc.1.size + l.length ∧
    (∀ k, k < acc.1.size → r.1[k]! = acc.1[k]!) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ r.2.2, holds V o.1) →
    ∀ (i0 : Nat) (ids : List Nat) (cth : Nat → CTh) (S : Nat → MTh CTh M) (Mm : Loc → UInt8),
      (∀ i < l.length, i0 + i ∈ ids) →
      (∀ i (hi : i < l.length), GThOK V kfi l[i] (cth (i0 + i))) →
      (∀ i < l.length, S (i0 + i) = ⟨nxOf M c p L.cap (cth (i0 + i)), 0, #[]⟩) →
      MemOK V m0 tg acc.2.1.get? Mm →
      ∃ starts M' S',
        Seq (proj (kstep (nxOf M c p L.cap))) (fun j => ⟨nxOf M c p L.cap (cth j), 0, #[]⟩)
          (List.range' i0 l.length) Mm starts M' ∧
        Reach (proj (kstep (nxOf M c p L.cap))) ids (S, Mm) (S', M') ∧
        (∀ j, ¬ (i0 ≤ j ∧ j < i0 + l.length) → S' j = S j) ∧
        MemOK V m0 tg r.2.1.get? M' ∧
        (∀ q ∈ starts, ∃ i < l.length, q.1 = i0 + i ∧
          FpOK L (proj (kstep (nxOf M c p L.cap))) (fun j => ⟨nxOf M c p L.cap (cth j), 0, #[]⟩)
            r.1[acc.1.size + i]! q) ∧
        (∀ i < l.length, GEndOK V kfi r.1[acc.1.size + i]!.endAt r.1[acc.1.size + i]!.th
          (S' (i0 + i)))
  | [], acc, d, r, d', h => by
    simp only [List.foldlM_nil] at h
    cases h
    refine ⟨Dag.Sub.refl _, fun _ h => h, by simp, fun _ _ => rfl, ?_⟩
    intro V mf _ _ i0 ids cth S Mm _ _ _ hmem
    exact ⟨[], Mm, S, .nil Mm, .refl _, fun _ _ => rfl, hmem, fun _ h => (nomatch h),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | th :: l, acc, d, r, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨acc1, d1, h1, h2⟩ := run_bind_ok h
    obtain ⟨ps, dx, s, hx, hm, rfl⟩ := hf acc th d acc1 d1 h1
    obtain ⟨hsub1, hsem1⟩ := thread_sim (M := M) hc hcap hS hinit hx hm
    obtain ⟨hsub2, hob2, hsz2, hpre2, hsem2⟩ := fold_sim hc hcap hS hinit hf l _ d1 r d' h2
    simp only [Array.size_push] at hsz2 hpre2
    have hpre : ∀ k, k < acc.1.size → r.1[k]! = acc.1[k]! := fun k hk => by
      rw [hpre2 k (by omega)]
      rw [getElem!_pos _ k (by simp; omega), getElem!_pos _ k hk, Array.getElem_push_lt]
    have hrs : r.1[acc.1.size]! = s := by
      rw [hpre2 _ (by omega), getElem!_pos _ _ (by simp), Array.getElem_push_eq]
    refine ⟨hsub1.trans hsub2, fun o ho => hob2 o (Array.mem_append_left _ ho),
      by simp only [List.length_cons]; omega, hpre, ?_⟩
    intro V mf hcons hobl i0 ids cth S Mm hids hth hS hmem
    have hcons1 : d1.Cons V m0 mf := Dag.Cons.mono hsub2 hcons
    have hobs : ∀ o ∈ s.obls, holds V o.1 := fun o ho => hobl o (hob2 o (Array.mem_append_right _ ho))
    obtain ⟨k, x', M', W, R, hsteps, hW, hR, hB, hmem', -, hend⟩ :=
      hsem1 V mf hcons1 hobs (cth i0) Mm (hth 0 (by simp)) hmem
    have hhalt : proj (kstep (nxOf M c p L.cap)) x' = .halt := by
      split at hend
      · obtain ⟨th', rfl⟩ := hend; rfl
      · obtain ⟨th', f, rfl, -⟩ := hend; rfl
      · exact hend.elim
    obtain ⟨starts, M'', S'', hseq, hreach, hframe, hmem'', hfp, hends⟩ :=
      hsem2 V mf hcons hobl (i0 + 1) ids cth (upd S i0 x') M'
        (fun i hi => by
          have := hids (i + 1) (by simp; omega)
          rwa [show i0 + (i + 1) = i0 + 1 + i by omega] at this)
        (fun i hi => by
          have := hth (i + 1) (by simp; omega)
          simpa [show i0 + (i + 1) = i0 + 1 + i by omega] using this)
        (fun i hi => by
          rw [upd_other _ _ (by omega)]
          have := hS (i + 1) (by simp; omega)
          rwa [show i0 + (i + 1) = i0 + 1 + i by omega] at this)
        hmem'
    simp only [Array.size_push] at hfp hends
    have hS0 : S i0 = ⟨nxOf M c p L.cap (cth i0), 0, #[]⟩ := by simpa using hS 0 (by simp)
    have hfoot := GroupLink.footprint_of_halt _ hsteps hhalt
    refine ⟨(i0, Mm) :: starts, M'', S'', ?_, ?_, ?_, hmem'', ?_, ?_⟩
    · rw [List.length_cons, List.range'_succ]
      exact .cons hsteps.1 hhalt hseq
    · refine Reach.trans _ _ ?_ hreach
      exact solo_reach _ _ (by simpa using hids 0 (by simp)) (by rw [hS0]; exact hsteps.1)
    · intro j hj
      simp only [List.length_cons] at hj
      rw [hframe j (by omega), upd_other _ _ (by omega)]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨0, by simp, by simp, ?_⟩
        rw [Nat.add_zero, hrs]
        intro a
        refine ⟨fun h => hW a (hfoot.1 a h), fun h => hR a (hfoot.2 a h), fun h => hB a ?_⟩
        rcases h with h | h
        · exact Or.inl (hfoot.1 a h)
        · exact Or.inr (hfoot.2 a h)
      · obtain ⟨i, hi, hq1, hfq⟩ := hfp q hq
        refine ⟨i + 1, by simp; omega, by omega, ?_⟩
        rwa [show acc.1.size + (i + 1) = acc.1.size + 1 + i by omega]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, hrs, Nat.add_zero, hframe i0 (by omega), upd_same]
        exact hend
      | succ i =>
        have := hends i (by simp at hi; omega)
        rwa [show acc.1.size + (i + 1) = acc.1.size + 1 + i by omega,
          show i0 + (i + 1) = i0 + 1 + i by omega]

/-- `runInterval` is a fold of `StepF` steps. -/
theorem runInterval_fold {ths : Array STh} {shared : Std.HashMap Loc Arg}
    {obls : Array (Arg × String)} {d d' : Dag} {r : IvAcc}
    (h : (runInterval c L init ths shared obls).run d = .ok (r, d')) :
    ∃ f, StepF c L init f ∧ (ths.toList.foldlM f (#[], shared, obls)).run d = .ok (r, d') := by
  unfold runInterval at h
  refine ⟨_, ?_, h⟩
  intro acc th d r d' h
  obtain ⟨sums, shared, obls⟩ := acc
  obtain ⟨ps, dx, h1, h2⟩ := run_bind_ok h
  obtain ⟨s, d2, h3, h4⟩ := run_bind_ok h2
  cases h4
  exact ⟨ps, dx, s, h1, h3, rfl⟩

/-- An interval: the threads one after another (`Seq`), an interleaving (`Reach`), the
footprints and ends their summaries give. -/
theorem interval_sim (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {ths : Array STh} {shared sh1 : Std.HashMap Loc Arg}
    {obls ob1 : Array (Arg × String)} {sums : Array TSum} {d d1 : Dag}
    (h : (runInterval c L init ths shared obls).run d = .ok ((sums, sh1, ob1), d1)) :
    d.Sub d1 ∧ (∀ o ∈ obls, o ∈ ob1) ∧ sums.size = ths.size ∧
    ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ ob1, holds V o.1) →
    ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < ths.size), GThOK V kfi ths[j] (cths j)) →
      MemOK V m0 tg shared.get? Mm →
      ∃ starts M' S',
        Seq (proj (kstep (nxOf M c p L.cap))) (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩)
          (List.range ths.size) Mm starts M' ∧
        Reach (proj (kstep (nxOf M c p L.cap))) (List.range ths.size)
          (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩, Mm) (S', M') ∧
        (∀ j, ths.size ≤ j → S' j = ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) ∧
        MemOK V m0 tg sh1.get? M' ∧
        (∀ q ∈ starts, ∃ i < ths.size, q.1 = i ∧
          FpOK L (proj (kstep (nxOf M c p L.cap))) (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩)
            sums[i]! q) ∧
        (∀ i < ths.size, GEndOK V kfi sums[i]!.endAt sums[i]!.th (S' i)) := by
  obtain ⟨f, hf, h⟩ := runInterval_fold h
  obtain ⟨hsub, hob, hsz, -, hsem⟩ := fold_sim (M := M) hc hcap hS hinit hf ths.toList _ d _ d1 h
  simp only [Array.length_toList, List.size_toArray, List.length_nil, Nat.zero_add] at hsz hsem
  refine ⟨hsub, hob, hsz, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
  obtain ⟨starts, M', S', hseq, hreach, hframe, hmem', hfp, hend⟩ :=
    hsem V mf hcons hobl 0 (List.range ths.size) cths
      (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm
      (fun i hi => by simpa using hi) (fun i hi => by simpa using hth i (by simpa using hi))
      (fun i hi => rfl) hmem
  rw [← List.range_eq_range'] at hseq
  refine ⟨starts, M', S', hseq, hreach, fun j hj => hframe j (by omega), hmem', ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, hq1, hf⟩ := hfp q hq
    exact ⟨i, hi, by simpa using hq1, by simpa using hf⟩
  · intro i hi
    simpa using hend i hi

/-- `PEnd`'s derived `==` is equality. -/
theorem pend_eq {a b : PEnd} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp_all [BEq.beq, instBEqPEnd.beq]

/-- The race check gives `SeqDRF` and the footprints are in bounds. -/
theorem drf_of {σ : Type} {step : σ → Act σ Loc UInt8} {S0 : Nat → σ} {sums : Array TSum}
    (hrf : raceFree sums = none) {starts : List (Nat × (Loc → UInt8))} {n base : Nat}
    (hsz : base + n ≤ sums.size)
    (hfp : ∀ q ∈ starts, ∃ i < n, q.1 = i ∧ FpOK L step S0 sums[base + i]! q) :
    SeqDRF step S0 starts ∧ StartsIn step (InB L) S0 starts := by
  refine ⟨fun p hp q hq hpq a hw => ?_, fun q hq a ha => ?_⟩
  · obtain ⟨ip, hip, hp1, hfp'⟩ := hfp p hp
    obtain ⟨iq, hiq, hq1, hfq⟩ := hfp q hq
    have hwa := (hfp' a).1 hw
    rw [getElem!_pos sums _ (by omega)] at hwa
    obtain ⟨n1, n2, n3⟩ := raceFree_ok hrf (i := base + ip) (j := base + iq) (by omega) (by omega)
      (by omega) hwa
    have e : sums[base + iq]! = sums[base + iq] := getElem!_pos sums _ (by omega)
    refine ⟨fun hr => ?_, fun hw' => n1 (e ▸ (hfq a).1 hw')⟩
    rcases (hfq a).2.1 hr with h | h
    · exact n2 (e ▸ h)
    · exact n3 (e ▸ h)
  · obtain ⟨i, -, -, hf⟩ := hfp q hq
    exact (hf a).2.2 ha

/-- `runFrom` succeeds: a `SeqRunIn` that ends with every thread returned. -/
theorem runFrom_sim (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) :
    ∀ (fuel iv : Nat) (ths : Array STh) (shared : Std.HashMap Loc Arg)
      (obls : Array (Arg × String)) (fp : Fp) (d : Dag) (res : GRes) (d' : Dag),
    (runFrom c L init fuel iv ths shared obls fp).run d = .ok (res, d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ res.obls) ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < ths.size), GThOK V kfi ths[j] (cths j)) →
      MemOK V m0 tg shared.get? Mm →
      ∃ fin, SeqRunIn (InB L) (kernel (nxOf M c p L.cap) ths.size)
          (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm fin ∧
        (∀ j < ths.size, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
        MemOK V m0 tg res.mem.get? fin.2
  | 0, iv, ths, shared, obls, fp, d, res, d', h => by
    simp only [runFrom] at h
    cases h
  | fuel + 1, iv, ths, shared, obls, fp, d, res, d', h => by
    simp only [runFrom] at h
    obtain ⟨⟨sums, sh1, ob1⟩, d1, h1, h2⟩ := run_bind_ok h
    clear h
    obtain ⟨hsub1, hob1, hsz, hsem1⟩ := interval_sim (M := M) hc hcap hS hinit h1
    dsimp only at h2
    split at h2
    · rename_i hany
      cases h2
      refine ⟨hsub1, hob1, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
      exfalso
      obtain ⟨_, _, _, -, -, -, -, -, hend⟩ := hsem1 V mf hcons hobl cths Mm hth hmem
      obtain ⟨i, hi, hfi⟩ := Array.any_eq_true.mp hany
      have := hend i (by omega)
      rw [getElem!_pos sums i hi] at this
      revert this hfi
      cases sums[i].endAt <;> simp [GEndOK]
    split at h2
    · cases h2
    rename_i _ hrf0
    have hrf : raceFree sums = none := by
      cases hr : raceFree sums with
      | none => rfl
      | some r => obtain ⟨l, i, j⟩ := r; exact (hrf0 l i j hr).elim
    clear hrf0
    split at h2
    · rename_i hall
      cases h2
      refine ⟨hsub1, hob1, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
      obtain ⟨starts, M', S', hseq, hreach, -, hmem', hfp, hend⟩ :=
        hsem1 V mf hcons hobl cths Mm hth hmem
      have hd : ∀ i < ths.size, ∃ th', S' i = ⟨.done th', 0, #[]⟩ := by
        intro i hi
        have := hend i hi
        have he : sums[i]!.endAt = .done := by
          rw [getElem!_pos sums i (by omega)]; exact pend_eq (Array.all_eq_true.mp hall i (by omega))
        rw [he] at this; exact this
      have hdrf := drf_of (L := L) hrf (n := ths.size) (base := 0) (by omega)
        (fun q hq => by obtain ⟨i, hi, h1, h2⟩ := hfp q hq; exact ⟨i, hi, h1, by simpa using h2⟩)
      refine ⟨(S', M'), .last hseq hdrf.1 hdrf.2 hreach ?_, hd, hmem'⟩
      intro i hi
      obtain ⟨th', he⟩ := hd i (List.mem_range.mp hi)
      rw [he]; rfl
    split at h2
    · split at h2
      · rename_i prio line pc _ hall
        obtain ⟨hsub2, hob2, hsem2⟩ := runFrom_sim hc hcap hS hinit fuel _ _ _ _ _ _ _ _ h2
        refine ⟨hsub1.trans hsub2, fun o ho => hob2 o (hob1 o ho), ?_⟩
        intro V mf hcons hobl cths Mm hth hmem
        obtain ⟨starts, M', S', hseq, hreach, hframe, hmem', hfp, hend⟩ :=
          hsem1 V mf (Dag.Cons.mono hsub2 hcons) (fun o ho => hobl o (hob2 o ho)) cths Mm hth hmem
        have hbar : ∀ i < ths.size, ∃ th', ∃ f, S' i = ⟨.barrier line prio f th', 0, #[]⟩ ∧
            GThOK V kfi sums[i]!.th th' := by
          intro i hi
          have := hend i hi
          have he : sums[i]!.endAt = .barrier prio line pc := by
            rw [getElem!_pos sums i (by omega)]
            exact pend_eq (Array.all_eq_true.mp hall i (by omega))
          rw [he] at this; exact this
        let cths' : Nat → CTh := fun j =>
          if hj : j < ths.size then Classical.choose (hbar j hj) else cths j
        have hc' : ∀ j (hj : j < ths.size), ∃ f,
            S' j = ⟨.barrier line prio f (cths' j), 0, #[]⟩ ∧ GThOK V kfi sums[j]!.th (cths' j) := by
          intro j hj
          simp only [cths', hj, dite_true]
          exact Classical.choose_spec (hbar j hj)
        obtain ⟨fin, hfin, hdone, hmemf⟩ := hsem2 V mf hcons hobl cths' M'
          (fun j hj => by
            obtain ⟨-, -, hg⟩ := hc' j (by simp at hj; omega)
            rw [getElem!_pos sums j (by simp at hj; omega)] at hg
            simpa using hg)
          hmem'
        rw [Array.size_map, hsz] at hfin hdone
        have hdrf := drf_of (L := L) hrf (n := ths.size) (base := 0) (by omega)
          (fun q hq => by obtain ⟨i, hi, h1, h2⟩ := hfp q hq; exact ⟨i, hi, h1, by simpa using h2⟩)
        refine ⟨fin, .next (t := line) hseq hdrf.1 hdrf.2 hreach ?_ ?_, hdone, hmemf⟩
        · intro i hi
          obtain ⟨f, he, -⟩ := hc' i (List.mem_range.mp hi)
          rw [he]; exact ⟨_, rfl⟩
        · have : barFire (kernel (nxOf M c p L.cap) ths.size) S' =
              fun j => ⟨nxOf M c p L.cap (cths' j), 0, #[]⟩ := by
            funext j
            unfold barFire
            split
            · rename_i hj
              obtain ⟨f, he, -⟩ := hc' j (List.mem_range.mp hj)
              rw [he]; rfl
            · rename_i hj
              have hj' : ths.size ≤ j := by
                have : ¬ j < ths.size := fun h => hj (List.mem_range.mpr h)
                omega
              rw [hframe j hj']
              have : ¬ j < ths.size := by omega
              simp [cths', this]
          rw [this]; exact hfin
      · cases h2
    · cases h2

/-- `runFrom` counts the intervals it runs. -/
theorem runFrom_iv : ∀ (fuel iv : Nat) (ths : Array STh) (shared : Std.HashMap Loc Arg)
      (obls : Array (Arg × String)) (fp : Fp) (d : Dag) (res : GRes) (d' : Dag),
    (runFrom c L init fuel iv ths shared obls fp).run d = .ok (res, d') → iv < res.intervals
  | 0, iv, ths, shared, obls, fp, d, res, d', h => by simp only [runFrom] at h; cases h
  | fuel + 1, iv, ths, shared, obls, fp, d, res, d', h => by
    simp only [runFrom] at h
    obtain ⟨⟨sums, sh1, ob1⟩, d1, -, h2⟩ := run_bind_ok h
    dsimp only at h2
    split at h2
    · cases h2; simp
    split at h2
    · cases h2
    split at h2
    · cases h2; simp
    split at h2
    · split at h2
      · have := runFrom_iv fuel _ _ _ _ _ _ _ _ h2; omega
      · cases h2
    · cases h2

theorem take_sum_succ : ∀ (l : List Nat) (g : Nat) (hg : g < l.length),
    (l.take (g + 1)).sum = (l.take g).sum + l[g]
  | [], g, hg => absurd hg (Nat.not_lt_zero _)
  | x :: l, 0, _ => by simp
  | x :: l, g + 1, hg => by
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
    rw [take_sum_succ l g (by simpa using hg)]; omega

theorem take_sum_le : ∀ (l : List Nat) (g : Nat), (l.take g).sum ≤ l.sum
  | [], g => by simp
  | x :: l, 0 => by simp
  | x :: l, g + 1 => by
    simp only [List.take_succ_cons, List.sum_cons]
    have := take_sum_le l g; omega

/-- Consecutive blocks of a fold of `StepF` steps (`sizes` threads each). -/
theorem blocks_aux (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {f : IvAcc → STh → DM IvAcc} (hf : StepF c L init f) :
    ∀ (sizes : List Nat) (l : List STh) (acc : IvAcc) (d : Dag) (r : IvAcc) (d' : Dag),
    l.length = sizes.sum → (l.foldlM f acc).run d = .ok (r, d') →
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ r.2.2, holds V o.1) →
    ∀ (cths : Nat → CTh) (Mm : Loc → UInt8),
      (∀ i (hi : i < l.length), GThOK V kfi l[i] (cths (acc.1.size + i))) →
      MemOK V m0 tg acc.2.1.get? Mm →
      ∃ ms : Nat → Loc → UInt8, ms 0 = Mm ∧ MemOK V m0 tg r.2.1.get? (ms sizes.length) ∧
        ∀ g (hg : g < sizes.length), ∃ starts S',
          Seq (proj (kstep (nxOf M c p L.cap)))
            (fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + (sizes.take g).sum + j)), 0, #[]⟩)
            (List.range sizes[g]) (ms g) starts (ms (g + 1)) ∧
          Reach (proj (kstep (nxOf M c p L.cap))) (List.range sizes[g])
            (fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + (sizes.take g).sum + j)), 0, #[]⟩, ms g)
            (S', ms (g + 1)) ∧
          (∀ q ∈ starts, ∃ i < sizes[g], q.1 = i ∧ FpOK L (proj (kstep (nxOf M c p L.cap)))
            (fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + (sizes.take g).sum + j)), 0, #[]⟩)
            r.1[acc.1.size + (sizes.take g).sum + i]! q) ∧
          (∀ i < sizes[g], GEndOK V kfi r.1[acc.1.size + (sizes.take g).sum + i]!.endAt
            r.1[acc.1.size + (sizes.take g).sum + i]!.th (S' i))
  | [], l, acc, d, r, d', hl, h => by
    intro V mf _ _ cths Mm _ hmem
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨fun _ => Mm, rfl, hmem, fun g hg => absurd hg (Nat.not_lt_zero _)⟩
  | s0 :: sizes, l, acc, d, r, d', hl, h => by
    intro V mf hcons hobl cths Mm hth hmem
    simp only [List.sum_cons] at hl
    rw [← List.take_append_drop s0 l, List.foldlM_append] at h
    obtain ⟨mid, dm, h1, h2⟩ := run_bind_ok h
    obtain ⟨-, -, hszA, -, hsemA⟩ := fold_sim (M := M) hc hcap hS hinit hf _ acc d mid dm h1
    obtain ⟨hsubB, hobB, -, hpreB, -⟩ := fold_sim (M := M) hc hcap hS hinit hf _ mid dm r d' h2
    have hlen1 : (l.take s0).length = s0 := by simp; omega
    rw [hlen1] at hszA
    obtain ⟨startsA, M1, S1, hseqA, hreachA, -, hmemA, hfpA, hendA⟩ :=
      hsemA V mf (Dag.Cons.mono hsubB hcons) (fun o ho => hobl o (hobB o ho)) 0 (List.range s0)
        (fun j => cths (acc.1.size + j)) (fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + j)), 0, #[]⟩)
        Mm (fun i hi => by simp at hi ⊢; omega)
        (fun i hi => by
          have := hth i (by simp at hi; omega)
          simpa using this)
        (fun i hi => rfl) hmem
    obtain ⟨ms', hms0, hmsl, hblk⟩ := blocks_aux hc hcap hS hinit hf sizes (l.drop s0) mid dm r d'
      (by simp; omega) h2 V mf hcons hobl cths M1
      (fun i hi => by
        have := hth (s0 + i) (by simp at hi; omega)
        simpa [hszA, Nat.add_assoc] using this)
      hmemA
    refine ⟨fun g => match g with | 0 => Mm | g + 1 => ms' g, rfl, by simpa using hmsl, ?_⟩
    intro g hg
    cases g with
    | zero =>
      simp only [List.take_zero, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      rw [hlen1, ← List.range_eq_range'] at hseqA
      refine ⟨startsA, S1, by simpa [hms0] using hseqA, by simpa [hms0] using hreachA, ?_, ?_⟩
      · intro q hq
        obtain ⟨i, hi, hq1, hfq⟩ := hfpA q hq
        rw [hlen1] at hi
        refine ⟨i, hi, by simpa using hq1, ?_⟩
        rw [hpreB _ (by omega)]
        simpa using hfq
      · intro i hi
        rw [hpreB _ (by omega)]
        have := hendA i (by rw [hlen1]; exact hi)
        simpa using this
    | succ g =>
      obtain ⟨starts, S', hs, hr, hfp, hend⟩ := hblk g (by simpa using hg)
      have hoff : mid.1.size + (sizes.take g).sum = acc.1.size + ((s0 :: sizes).take (g + 1)).sum := by
        simp only [List.take_succ_cons, List.sum_cons, hszA]; omega
      rw [hoff] at hs hr hfp hend
      exact ⟨starts, S', hs, hr, hfp, hend⟩

-- MAIN

/-- **A threadgroup.** -/
theorem runGroup_sim (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {th0 : Array STh} {d d' : Dag} {res : GRes}
    (h : (runGroup c L init th0).run d = .ok (res, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ (ths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < th0.size), GThOK V kfi th0[j] (ths j)) →
      MemOK V m0 tg (fun _ => none) Mm →
      ∃ fin, SeqRunIn (InB L) (kernel (nxOf M c p L.cap) th0.size)
          (fun j => ⟨nxOf M c p L.cap (ths j), 0, #[]⟩) Mm fin ∧
        (∀ j < th0.size, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
        MemOK V m0 tg res.mem.get? fin.2 := by
  unfold runGroup at h
  obtain ⟨hsub, -, hsem⟩ := runFrom_sim (M := M) hc hcap hS hinit _ _ _ _ _ _ _ _ _ h
  refine ⟨hsub, fun V mf hcons hobl ths Mm hth hmem => hsem V mf hcons hobl ths Mm hth ?_⟩
  intro l
  have := hmem l
  simpa [Std.HashMap.get?_eq_getElem?] using this

/-- **Threadgroups without barriers**: a run of one interval, split into consecutive blocks of
`sizes` threads; block `g` starts at thread `(sizes.take g).sum`, on memory `ms g`. -/
theorem runGroup_blocks (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {th0 : Array STh} {d d' : Dag} {res : GRes}
    (h : (runGroup c L init th0).run d = .ok (res, d')) (h1 : res.intervals = 1) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ (ths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < th0.size), GThOK V kfi th0[j] (ths j)) →
      MemOK V m0 tg (fun _ => none) Mm →
      ∀ sizes : List Nat, sizes.sum = th0.size →
      ∃ ms : Nat → Loc → UInt8, ms 0 = Mm ∧ MemOK V m0 tg res.mem.get? (ms sizes.length) ∧
        ∀ g (hg : g < sizes.length), ∃ fin, fin.2 = ms (g + 1) ∧
          SeqRunIn (InB L) (kernel (nxOf M c p L.cap) sizes[g])
            (fun j => ⟨nxOf M c p L.cap (ths ((sizes.take g).sum + j)), 0, #[]⟩) (ms g) fin ∧
          (∀ j < sizes[g], ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) := by
  unfold runGroup at h
  cases hmx : L.maxIntervals with
  | zero => rw [hmx] at h; simp only [runFrom] at h; cases h
  | succ fuel =>
  rw [hmx] at h
  simp only [runFrom] at h
  obtain ⟨⟨sums, sh1, ob1⟩, d1, h1i, h2⟩ := run_bind_ok h
  clear h
  obtain ⟨hsub1, hob1, hsz, hsem1⟩ := interval_sim (M := M) hc hcap hS hinit h1i
  have hemp : ∀ {V : Nat → PBV} {Mm : Loc → UInt8}, MemOK V m0 tg (fun _ => none) Mm →
      MemOK V m0 tg ({} : Std.HashMap Loc Arg).get? Mm := fun hmem l => by
    have := hmem l
    simpa [Std.HashMap.get?_eq_getElem?] using this
  dsimp only at h2
  split at h2
  · rename_i hany
    cases h2
    refine ⟨hsub1, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
    exfalso
    obtain ⟨_, _, _, -, -, -, -, -, hend⟩ := hsem1 V mf hcons hobl cths Mm hth (hemp hmem)
    obtain ⟨i, hi, hfi⟩ := Array.any_eq_true.mp hany
    have := hend i (by omega)
    rw [getElem!_pos sums i hi] at this
    revert this hfi
    cases sums[i].endAt <;> simp [GEndOK]
  split at h2
  · cases h2
  rename_i _ hrf0
  have hrf : raceFree sums = none := by
    cases hr : raceFree sums with
    | none => rfl
    | some r => obtain ⟨l, i, j⟩ := r; exact (hrf0 l i j hr).elim
  clear hrf0
  split at h2
  · rename_i hall
    cases h2
    refine ⟨hsub1, fun V mf hcons hobl ths Mm hth hmem sizes hsum => ?_⟩
    obtain ⟨f, hf, hfold⟩ := runInterval_fold h1i
    obtain ⟨ms, hms0, hmsl, hblk⟩ := blocks_aux (M := M) hc hcap hS hinit hf sizes th0.toList (#[], {}, #[]) d _ _
      (by simp [hsum]) hfold V mf hcons hobl ths Mm
      (fun i hi => by simpa using hth i (by simpa using hi)) (hemp hmem)
    refine ⟨ms, hms0, hmsl, fun g hg => ?_⟩
    obtain ⟨starts, S', hseq, hreach, hfp, hend⟩ := hblk g hg
    simp only [List.size_toArray, List.length_nil, Nat.zero_add] at hseq hreach hfp hend
    have hbound : (sizes.take g).sum + sizes[g] ≤ sums.size := by
      rw [← take_sum_succ sizes g hg, hsz, ← hsum]; exact take_sum_le _ _
    have hd : ∀ i < sizes[g], ∃ th', S' i = ⟨.done th', 0, #[]⟩ := by
      intro i hi
      have := hend i hi
      have he : sums[(sizes.take g).sum + i]!.endAt = .done := by
        rw [getElem!_pos sums _ (by omega)]
        exact pend_eq (Array.all_eq_true.mp hall _ (by omega))
      rw [he] at this; exact this
    have hdrf := drf_of (L := L) hrf (n := sizes[g]) (base := (sizes.take g).sum) hbound hfp
    refine ⟨(S', ms (g + 1)), rfl, .last hseq hdrf.1 hdrf.2 hreach ?_, hd⟩
    intro i hi
    obtain ⟨th', he⟩ := hd i (List.mem_range.mp hi)
    rw [he]; rfl
  split at h2
  · split at h2
    · have := runFrom_iv _ _ _ _ _ _ _ _ _ h2; omega
    · cases h2
  · cases h2

end

end AIRLean.Prove
