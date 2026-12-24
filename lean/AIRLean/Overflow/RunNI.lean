import AIRLean.Overflow.Check
import AIRLean.Overflow.Run
import AIRLean.Overflow.DemandedGuard

/-!
# The taint of a thread run

`run` marks the registers that depend on loaded data (`data`: the havocs the lowering made for
loaded values, call results, unknown recorded values) and stops at a branch or `assume` on such a
register. `run_ni`: a finding `run` reports untainted is found again, with the same offsets, by
the run that gives the data havocs any other values in their ranges (and every other havoc the
same value). So a wrap `overflowcheck` calls DEFINITE does not rest on the values the model
picked for the data (`definite_sound`): with the thread ids of the witness and the recorded
launch, every value of the loaded data reaches the access with the same wrap.
-/

namespace AIRLean.Overflow

/-- Two register files of one size agree on every register the taint marks clean. -/
def Agree (t : Array Bool) (s₁ s₂ : Regs) : Prop :=
  t.size = s₁.size ∧ s₁.size = s₂.size ∧ ∀ i, t.getD i false = false → s₁.get i = s₂.get i

theorem taint_set (t : Array Bool) (d i : Nat) (b : Bool) :
    (t.setIfInBounds d b).getD i false = if d = i ∧ d < t.size then b else t.getD i false := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : d = i
  · subst h1; by_cases h2 : d < t.size <;> simp [h2]
  · simp [h1]

theorem opnd_eq {t : Array Bool} {s₁ s₂ : Regs} (h : Agree t s₁ s₂) {a : Opnd}
    (ha : a.taint t = false) : a.ir s₁ = a.ir s₂ ∧ a.ex s₁ = a.ex s₂ := by
  cases a with
  | r i => have := h.2.2 i ha; simp [Opnd.ir, Opnd.ex, this]
  | k v => simp [Opnd.ir, Opnd.ex]

theorem cond_eq {t : Array Bool} {s₁ s₂ : Regs} (h : Agree t s₁ s₂) :
    ∀ c : Cond, c.taint t = false → c.eval s₁ = c.eval s₂
  | .cmp p w a b, hc => by
    simp only [Cond.taint, Bool.or_eq_false_iff] at hc
    simp [Cond.eval, (opnd_eq h hc.1).1, (opnd_eq h hc.2).1]
  | .and c d, hc => by
    simp only [Cond.taint, Bool.or_eq_false_iff] at hc
    simp [Cond.eval, cond_eq h c hc.1, cond_eq h d hc.2]
  | .or c d, hc => by
    simp only [Cond.taint, Bool.or_eq_false_iff] at hc
    simp [Cond.eval, cond_eq h c hc.1, cond_eq h d hc.2]
  | .not c, hc => by simp [Cond.eval, cond_eq h c hc]
  | .lit _, _ => rfl
  | .rng a lo hi, hc => by simp [Cond.eval, (opnd_eq h hc).1]

theorem agree_put {t : Array Bool} {s₁ s₂ : Regs} (h : Agree t s₁ s₂) (d : Nat) (b : Bool)
    (v₁ v₂ : Int × Int) (hv : b = false → v₁ = v₂) :
    Agree (t.setIfInBounds d b) (s₁.put d v₁) (s₂.put d v₂) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun i hi => ?_⟩
  rw [taint_set] at hi
  rw [Regs.get_put, Regs.get_put]
  by_cases hd : d = i ∧ d < t.size
  · rw [ite_eq_left hd] at hi
    rw [ite_eq_left ⟨hd.1, h1 ▸ hd.2⟩, ite_eq_left ⟨hd.1, h2 ▸ h1 ▸ hd.2⟩]
    exact hv hi
  · rw [ite_eq_right hd] at hi
    rw [ite_eq_right (by rw [← h1]; exact hd), ite_eq_right (by rw [← h2, ← h1]; exact hd)]
    exact h3 i hi

/-- The taint after an instruction reads the registers only through untainted operands. -/
theorem taintIns_eq {t : Array Bool} {s₁ s₂ : Regs} (h : Agree t s₁ s₂) (data : Nat → Bool)
    (i : Ins) : taintIns data s₁ t i = taintIns data s₂ t i := by
  cases i with
  | anch op d w a b =>
    simp only [taintIns]
    cases ha : a.taint t
    · cases hb : b.taint t
      · rw [(opnd_eq h ha).1, (opnd_eq h hb).1]
      · simp
    · simp
  | _ => rfl

/-- The havocs of the program. -/
def HavocIn (p : Prog) (d : Nat) (lo hi : Int) : Prop :=
  ∃ b pc : Nat, (p.insOf b)[pc]? = some (Ins.havoc d lo hi)

theorem exec_ni {t : Array Bool} {s₁ s₂ r₁ : Regs} (h : Agree t s₁ s₂) (data : Nat → Bool)
    (pick pick' : Nat → Int) (hp : ∀ r, data r = false → pick' r = pick r) (i : Ins)
    (hr : ∀ d lo hi, i = .havoc d lo hi → data d = true → lo ≤ pick' d ∧ pick' d ≤ hi)
    (hna : taintedAssume t i = false) (he : execIns s₁ (havocOf pick i) i = some r₁) :
    ∃ r₂, execIns s₂ (havocOf pick' i) i = some r₂ ∧ Agree (taintIns data s₁ t i) r₁ r₂ := by
  cases i with
  | ring op d a b =>
    simp only [execIns, Option.some.injEq] at he; subst he
    refine ⟨_, rfl, agree_put h d _ _ _ fun hb => ?_⟩
    simp only [Bool.or_eq_false_iff] at hb
    rw [(opnd_eq h hb.1).1, (opnd_eq h hb.2).1, (opnd_eq h hb.1).2, (opnd_eq h hb.2).2]
  | sext d w a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    refine ⟨_, rfl, agree_put h d _ _ _ fun hb => ?_⟩
    rw [(opnd_eq h hb).1, (opnd_eq h hb).2]
  | zext d w a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    refine ⟨_, rfl, agree_put h d _ _ _ fun hb => ?_⟩
    rw [(opnd_eq h hb).1, (opnd_eq h hb).2]
  | anch op d w a b =>
    simp only [execIns, havocOf, Option.some.injEq] at he ⊢; subst he
    refine ⟨_, rfl, agree_put h d _ _ _ fun hb => ?_⟩
    simp only [Bool.or_eq_false_iff] at hb
    rw [(opnd_eq h hb.1.1).1, (opnd_eq h hb.1.2).1, (opnd_eq h hb.1.1).2, (opnd_eq h hb.1.2).2]
  | copy d a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    refine ⟨_, rfl, agree_put h d _ _ _ fun hb => ?_⟩
    rw [(opnd_eq h hb).1, (opnd_eq h hb).2]
  | setc d c =>
    simp only [execIns, Option.some.injEq] at he; subst he
    refine ⟨_, rfl, agree_put h d _ _ _ fun hb => ?_⟩
    rw [cond_eq h c hb]
  | select d c a b =>
    simp only [execIns, Option.some.injEq] at he; subst he
    refine ⟨_, rfl, agree_put h d _ _ _ fun hb => ?_⟩
    simp only [Bool.or_eq_false_iff] at hb
    rw [cond_eq h c hb.1.1, (opnd_eq h hb.1.2).1, (opnd_eq h hb.2).1, (opnd_eq h hb.1.2).2,
      (opnd_eq h hb.2).2]
  | havoc d lo hi =>
    simp only [execIns, havocOf] at he ⊢
    by_cases hin : lo ≤ pick d ∧ pick d ≤ hi
    · simp only [hin, and_self, ite_true, Option.some.injEq] at he; subst he
      have hin' : lo ≤ pick' d ∧ pick' d ≤ hi := by
        cases hd : data d
        · rw [hp d hd]; exact hin
        · exact hr d lo hi rfl hd
      refine ⟨s₂.put d (pick' d, pick' d), by simp [hin'], agree_put h d _ _ _ fun hb => ?_⟩
      rw [hp d hb]
    · simp [hin] at he
  | assume c =>
    simp only [taintedAssume] at hna
    simp only [execIns] at he ⊢
    split at he
    · next hc =>
      simp only [Option.some.injEq] at he; subst he
      exact ⟨s₂, by rw [← cond_eq h c hna, ite_eq_left hc], h⟩
    · cases he
  | acc id a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    exact ⟨s₂, rfl, h⟩

theorem moves_agree {t : Array Bool} {s₁ s₂ : Regs} (h : Agree t s₁ s₂) :
    ∀ (ms : List (Nat × Opnd)) (tc : Array Bool) (c₁ c₂ : Regs), Agree tc c₁ c₂ →
      Agree (ms.foldl (fun acc m => acc.setIfInBounds m.1 (m.2.taint t)) tc)
        (ms.foldl (fun acc m => acc.put m.1 (m.2.ir s₁, m.2.ex s₁)) c₁)
        (ms.foldl (fun acc m => acc.put m.1 (m.2.ir s₂, m.2.ex s₂)) c₂)
  | [], _, _, _, hc => hc
  | m :: ms, tc, c₁, c₂, hc => by
    simp only [List.foldl_cons]
    apply moves_agree h ms
    apply agree_put hc m.1 _ _ _ fun hb => ?_
    rw [(opnd_eq h hb).1, (opnd_eq h hb).2]

theorem firstEdge_ge {s : Regs} : ∀ {es : List (Cond × Edge)} {n k : Nat},
    firstEdge s es n = some k → n ≤ k
  | [], _, _, h => by simp [firstEdge] at h
  | (c, _) :: es, n, k, h => by
    simp only [firstEdge] at h
    split at h
    · simp at h; omega
    · have := firstEdge_ge h; omega

theorem firstEdge_eq {t : Array Bool} {s₁ s₂ : Regs} (h : Agree t s₁ s₂) :
    ∀ {es : List (Cond × Edge)} {n k : Nat}, firstEdge s₁ es n = some k →
      (es.take (k + 1 - n)).any (fun ce => ce.1.taint t) = false → firstEdge s₂ es n = some k
  | [], _, _, h1, _ => by simp [firstEdge] at h1
  | (c, e) :: es, n, k, h1, ht => by
    have hk := firstEdge_ge h1
    obtain ⟨m, hm⟩ : ∃ m, k + 1 - n = m + 1 := ⟨k - n, by omega⟩
    rw [hm, List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff] at ht
    simp only [firstEdge] at h1 ⊢
    rw [← cond_eq h c ht.1]
    split
    · simpa [*] using h1
    · rw [ite_eq_right (by assumption)] at h1
      exact firstEdge_eq h h1 (by rw [show k + 1 - (n + 1) = m by omega]; exact ht.2)

theorem run_mono (p : Prog) (pick : Nat → Int) (data : Nat → Bool) :
    ∀ (fuel : Nat) (s : St) (t : Array Bool) (found : Array Finding),
      ∀ f ∈ found, f ∈ (run p pick data fuel s t found).1 := by
  intro fuel
  induction fuel with
  | zero => intro s t found f hf; simpa [run] using hf
  | succ fuel ih =>
    intro s t found f hf
    simp only [run]
    split
    · exact hf
    · split
      · next i _ =>
        split
        · exact hf
        have hf' : f ∈ (match i with
            | .acc id a =>
              if canonS 64 (a.ir s.regs) ≠ a.ex s.regs then
                found.push ⟨id, canonS 64 (a.ir s.regs), a.ex s.regs, a.taint t⟩
              else found
            | _ => found) := by
          split
          · split
            · exact Array.mem_push.mpr (.inl hf)
            · exact hf
          · exact hf
        split
        · exact ih _ _ _ f hf'
        · exact hf'
      · split
        · exact hf
        · split
          · exact hf
          · split
            · exact ih _ _ _ f hf
            · exact hf

/-- **Taint soundness of a thread run.** Two runs from states at the same point whose registers
agree where the taint is clean, one picking `pick` and the other `pick'` (the same value for
every havoc that is not data, any value in its range for a data havoc): every untainted finding
of the first is an earlier finding or a finding of the second. -/
theorem run_ni (p : Prog) (pick pick' : Nat → Int) (data : Nat → Bool)
    (hp : ∀ r, data r = false → pick' r = pick r)
    (hr : ∀ d lo hi, HavocIn p d lo hi → data d = true → lo ≤ pick' d ∧ pick' d ≤ hi) :
    ∀ (fuel : Nat) (s₁ s₂ : St) (t : Array Bool) (found₁ found₂ : Array Finding),
      s₁.blk = s₂.blk → s₁.pc = s₂.pc → Agree t s₁.regs s₂.regs →
      ∀ f ∈ (run p pick data fuel s₁ t found₁).1, f.tainted = false →
        f ∈ found₁ ∨ f ∈ (run p pick' data fuel s₂ t found₂).1 := by
  intro fuel
  induction fuel with
  | zero => intro s₁ s₂ t found₁ found₂ _ _ _ f hf _; left; simpa [run] using hf
  | succ fuel ih =>
    intro s₁ s₂ t found₁ found₂ hb hpc hag f hf hft
    simp only [run] at hf ⊢
    rw [← hb, ← hpc]
    split at hf
    · left; exact hf
    · next b hbk =>
      split at hf
      · next i hi =>
        split at hf
        · left; exact hf
        next hna =>
        rw [ite_eq_right hna]
        simp only [Bool.not_eq_true] at hna
        -- the finding pushed at this step, if any, is pushed by both runs
        let F₁ := (match i with
            | .acc id a =>
              if canonS 64 (a.ir s₁.regs) ≠ a.ex s₁.regs then
                found₁.push ⟨id, canonS 64 (a.ir s₁.regs), a.ex s₁.regs, a.taint t⟩
              else found₁
            | _ => found₁)
        let F₂ := (match i with
            | .acc id a =>
              if canonS 64 (a.ir s₂.regs) ≠ a.ex s₂.regs then
                found₂.push ⟨id, canonS 64 (a.ir s₂.regs), a.ex s₂.regs, a.taint t⟩
              else found₂
            | _ => found₂)
        have hF : ∀ g ∈ F₁, g.tainted = false → g ∈ found₁ ∨ g ∈ F₂ := by
          intro g hg hgt
          simp only [F₁, F₂] at hg ⊢
          cases i with
          | acc id a =>
            simp only at hg ⊢
            split at hg
            · next hne =>
              rcases Array.mem_push.mp hg with hg | hg
              · exact .inl hg
              · subst hg
                have ha := opnd_eq hag (show a.taint t = false from hgt)
                right
                rw [← ha.1, ← ha.2, ite_eq_left hne]
                exact Array.mem_push_self
            · exact .inl hg
          | _ => exact .inl hg
        have hmono : ∀ g, g ∈ F₂ → g ∈ (match p.step s₂ (havocOf pick' i) 0 with
            | some s' => run p pick' data fuel s' (taintIns data s₂.regs t i) F₂
            | none => (F₂, "stuck")).1 := by
          intro g hg
          split
          · exact run_mono p pick' data fuel _ _ _ g hg
          · exact hg
        split at hf
        · next s₁' hs₁ =>
          -- the second run takes the same step
          have hins : (p.insOf s₁.blk)[s₁.pc]? = some i := by simp [Prog.insOf, hbk, hi]
          unfold Prog.step at hs₁
          rw [hbk] at hs₁
          simp only [hi, Option.map_eq_some_iff] at hs₁
          obtain ⟨r₁, he, rfl⟩ := hs₁
          have hr' : ∀ d lo hi, i = .havoc d lo hi → data d = true → lo ≤ pick' d ∧ pick' d ≤ hi :=
            fun d lo hi hh hd => hr d lo hi ⟨s₁.blk, s₁.pc, hh ▸ hins⟩ hd
          obtain ⟨r₂, he₂, hag'⟩ := exec_ni hag data pick pick' hp i hr' hna he
          have hs₂ : p.step s₂ (havocOf pick' i) 0 = some { s₂ with pc := s₂.pc + 1, regs := r₂ } := by
            unfold Prog.step
            rw [← hb, hbk]
            simp only
            rw [← hpc, hi]
            simp [he₂]
          rcases ih ⟨s₁.blk, s₁.pc + 1, r₁⟩ ⟨s₂.blk, s₂.pc + 1, r₂⟩ _ F₁ F₂ hb (by simp [hpc]) hag' f hf hft
            with h1 | h1
          · rcases hF f h1 hft with h2 | h2
            · exact .inl h2
            · right; exact hmono f h2
          · right
            rw [hs₂]
            simp only
            rw [← taintIns_eq hag data i]
            exact h1
        · rcases hF f hf hft with h2 | h2
          · exact .inl h2
          · right; exact hmono f h2
      · next hi =>
        split at hf
        · left; exact hf
        · next k hk =>
          split at hf
          · left; exact hf
          · next hnt =>
            simp only [Bool.not_eq_true] at hnt
            rw [firstEdge_eq hag hk (by simpa using hnt)]
            simp only
            rw [ite_eq_right (by simpa using hnt)]
            split at hf
            · next s₁' hs₁ =>
              unfold Prog.step at hs₁
              rw [hbk] at hs₁
              simp only [hi] at hs₁
              split at hs₁
              · next c e hce =>
                split at hs₁
                · next hcond =>
                  simp only [Option.some.injEq] at hs₁
                  subst hs₁
                  -- the edge's condition is among the untainted ones
                  have hct : c.taint t = false := by
                    have hk' : (b.term.take (k + 1))[k]? = some (c, e) := by
                      rw [List.getElem?_take]; simp [hce]
                    have := List.any_eq_false.mp hnt _ (List.mem_of_getElem? hk')
                    simpa using this
                  have hs₂ : p.step s₂ 0 k = some ⟨e.tgt, 0, applyMoves s₂.regs e.moves⟩ := by
                    unfold Prog.step
                    rw [← hb, hbk]
                    simp only
                    rw [← hpc, hi]
                    simp only [hce]
                    rw [ite_eq_left ⟨hcond.1, by rw [← cond_eq hag c hct]; exact hcond.2⟩]
                  rw [hs₂]
                  simp only
                  have hag' := moves_agree hag e.moves t s₁.regs s₂.regs hag
                  simp only [hce, Option.map_some, Option.getD_some] at hf ⊢
                  exact ih ⟨e.tgt, 0, applyMoves s₁.regs e.moves⟩ ⟨e.tgt, 0, applyMoves s₂.regs e.moves⟩ _ found₁ found₂ rfl rfl
                    hag' f hf hft
                · cases hs₁
              · cases hs₁
            · left; exact hf

/-- `overflowcheck`'s DEFINITE for a recorded launch: the wrap is untainted, its exact offset is
inside a buffer of at most `cap` bytes, no `nsw`/`nuw` flag is on the offset's computation
(a wrap there is undefined behaviour the compiler may evaluate in 64 bits), and no DemandedBits
guard (`demandedReasons`) downgraded the wrap to undecided/SUSPECT. -/
def definiteWrap (cap size : Int) (flags : List String) (f : Finding)
    (demandedReasons : List String := []) : Bool :=
  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty &&
    demandedReasons.isEmpty

/-- **DEFINITE overflow.** A wrap `definiteWrap` accepts from a thread run is found by the run
with every other value of the data havocs in their ranges (the same thread ids and recorded
values), and each of those runs reaches it (`run_sound`): a reachable state at the access whose
64-bit IR offset is not the exact offset, which lies inside the buffer. -/
theorem definite_sound (p : Prog) (pick pick' : Nat → Int) (data : Nat → Bool) (fuel : Nat)
    (hp : ∀ r, data r = false → pick' r = pick r)
    (hr : ∀ d lo hi, HavocIn p d lo hi → data d = true → lo ≤ pick' d ∧ pick' d ≤ hi)
    {t : Array Bool} (ht : t.size = p.nregs) {cap size : Int} {flags : List String} {f : Finding}
    (hf : f ∈ (run p pick data fuel p.init t #[]).1) (hd : definiteWrap cap size flags f = true) :
    f ∈ (run p pick' data fuel p.init t #[]).1 ∧ Found p f ∧ 0 ≤ f.ex ∧ f.ex + size ≤ cap ∧
      flags = [] := by
  simp only [definiteWrap, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.isEmpty_iff, List.isEmpty_nil] at hd
  obtain ⟨⟨⟨⟨hft, h0⟩, hcap⟩, hfl⟩, _⟩ := hd
  have hag : Agree t p.init.regs p.init.regs := by
    refine ⟨by simp [Prog.init, ht], rfl, fun _ _ => rfl⟩
  have h2 := run_ni p pick pick' data hp hr fuel p.init p.init t #[] #[] rfl rfl hag f hf hft
  have h2 : f ∈ (run p pick' data fuel p.init t #[]).1 := by simpa using h2
  exact ⟨h2, run_sound p pick' data fuel p.init t #[] Reach.init (by simp) f h2, h0, hcap, hfl⟩

/-- Any DemandedBits guard downgrade reason forces `definiteWrap` to `false` (undecided/SUSPECT). -/
theorem definiteWrap_downgrades_on_guard (cap size : Int) (flags : List String) (f : Finding)
    {demandedReasons : List String} (h : demandedReasons ≠ []) :
    definiteWrap cap size flags f demandedReasons = false := by
  cases demandedReasons with
  | nil => exact False.elim (h rfl)
  | cons _ _ => simp [definiteWrap]

/-- A thread-run finding annotated with any DemandedBits guard downgrade reasons evaluated at the
exact register state when `.acc` executed. -/
structure GuardedFinding where
  finding : Finding
  demandedReasons : List String := []
  deriving Repr, Inhabited

/-- Run one thread identically to `run`, additionally evaluating `demandedReasonsAt` at each
access where a wrap is recorded. -/
def runGuarded (p : Prog) (pick : Nat → Int) (data : Nat → Bool)
    (guards : Array DemandedSite) (accSlices : Std.HashMap Nat (Std.HashSet Nat)) :
    Nat → St → Array Bool → Array GuardedFinding → Array GuardedFinding × String
  | 0, _, _, found => (found, "fuel")
  | fuel + 1, s, t, found =>
    match p.blocks[s.blk]? with
    | none => (found, "stuck")
    | some b =>
      match b.ins[s.pc]? with
      | some i =>
        if taintedAssume t i then (found, "tainted assume") else
        let found := match i with
          | .acc id a =>
            if canonS 64 (a.ir s.regs) ≠ a.ex s.regs then
              let f : Finding := ⟨id, canonS 64 (a.ir s.regs), a.ex s.regs, a.taint t⟩
              let rs := demandedReasonsAt guards (accSlices.getD id {}) id s.regs
              found.push ⟨f, rs⟩
            else found
          | _ => found
        match p.step s (havocOf pick i) 0 with
        | some s' => runGuarded p pick data guards accSlices fuel s' (taintIns data s.regs t i) found
        | none => (found, "stuck")
      | none =>
        match firstEdge s.regs b.term 0 with
        | none => (found, "ret")
        | some k =>
          if (b.term.take (k + 1)).any (fun ce => ce.1.taint t) then (found, "tainted branch")
          else match p.step s 0 k with
            | some s' =>
              runGuarded p pick data guards accSlices fuel s'
                (taintMoves t ((b.term[k]?.map (·.2.moves)).getD [])) found
            | none => (found, "stuck")

private theorem map_accStep (guards : Array DemandedSite)
    (accSlices : Std.HashMap Nat (Std.HashSet Nat)) (s : St) (t : Array Bool)
    (found : Array GuardedFinding) (i : Ins) :
    (match i with
     | .acc id a =>
       if canonS 64 (a.ir s.regs) ≠ a.ex s.regs then
         found.push ⟨⟨id, canonS 64 (a.ir s.regs), a.ex s.regs, a.taint t⟩,
           demandedReasonsAt guards (accSlices.getD id {}) id s.regs⟩
       else found
     | _ => found).map GuardedFinding.finding =
    (match i with
     | .acc id a =>
       if canonS 64 (a.ir s.regs) ≠ a.ex s.regs then
         (found.map GuardedFinding.finding).push
           ⟨id, canonS 64 (a.ir s.regs), a.ex s.regs, a.taint t⟩
       else found.map GuardedFinding.finding
     | _ => found.map GuardedFinding.finding) := by
  cases i with
  | acc id a =>
    dsimp only
    split
    · simp [Array.map_push]
    · rfl
  | _ => rfl

/-- `runGuarded` produces the exact same sequence of underlying `Finding`s as `run`. -/
theorem runGuarded_findings_eq (p : Prog) (pick : Nat → Int) (data : Nat → Bool)
    (guards : Array DemandedSite) (accSlices : Std.HashMap Nat (Std.HashSet Nat)) :
    ∀ (fuel : Nat) (s : St) (t : Array Bool) (found : Array GuardedFinding),
      (runGuarded p pick data guards accSlices fuel s t found).1.map GuardedFinding.finding =
        (run p pick data fuel s t (found.map GuardedFinding.finding)).1 := by
  intro fuel
  induction fuel with
  | zero => intro s t found; rfl
  | succ fuel ih =>
    intro s t found
    simp only [runGuarded, run]
    cases hb : p.blocks[s.blk]? with
    | none => simp
    | some b =>
      simp only
      cases hi : b.ins[s.pc]? with
      | some i =>
        simp only
        by_cases hta : taintedAssume t i = true
        · simp [hta]
        · simp only [hta, Bool.false_eq_true, ↓reduceIte]
          cases hs : p.step s (havocOf pick i) 0 with
          | none => exact map_accStep guards accSlices s t found i
          | some s' =>
            simp only
            rw [ih, map_accStep]
            rfl
      | none =>
        simp only
        cases hfe : firstEdge s.regs b.term 0 with
        | none => simp
        | some k =>
          simp only
          by_cases htb : ((b.term.take (k + 1)).any (fun ce => ce.1.taint t)) = true
          · simp [htb]
          · simp only [htb, Bool.false_eq_true, ↓reduceIte]
            cases hs : p.step s 0 k with
            | none => simp
            | some s' => exact ih _ _ _

/-- **DEFINITE overflow with DemandedBits guards.** Any guarded finding accepted by `definiteWrap`
has `demandedReasons = []` and inherits full `definite_sound` guarantees. -/
theorem definiteWrap_guarded_sound (p : Prog) (pick pick' : Nat → Int) (data : Nat → Bool)
    (guards : Array DemandedSite) (accSlices : Std.HashMap Nat (Std.HashSet Nat)) (fuel : Nat)
    (hp : ∀ r, data r = false → pick' r = pick r)
    (hr : ∀ d lo hi, HavocIn p d lo hi → data d = true → lo ≤ pick' d ∧ pick' d ≤ hi)
    {t : Array Bool} (ht : t.size = p.nregs) {cap size : Int} {flags : List String}
    {gf : GuardedFinding}
    (hf : gf ∈ (runGuarded p pick data guards accSlices fuel p.init t #[]).1)
    (hd : definiteWrap cap size flags gf.finding gf.demandedReasons = true) :
    gf.finding ∈ (run p pick' data fuel p.init t #[]).1 ∧ Found p gf.finding ∧
      0 ≤ gf.finding.ex ∧ gf.finding.ex + size ≤ cap ∧ flags = [] ∧ gf.demandedReasons = [] := by
  have hmem : gf.finding ∈ (run p pick data fuel p.init t #[]).1 := by
    have hmap := runGuarded_findings_eq p pick data guards accSlices fuel p.init t #[]
    simp only [Array.map_empty] at hmap
    rw [← hmap]
    exact Array.mem_map.mpr ⟨gf, hf, rfl⟩
  have hgr : gf.demandedReasons = [] := by
    simp only [definiteWrap, Bool.and_eq_true, List.isEmpty_iff] at hd
    exact hd.2
  have hd0 : definiteWrap cap size flags gf.finding = true := by
    rw [hgr] at hd
    exact hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := definite_sound p pick pick' data fuel hp hr ht hmem hd0
  exact ⟨h1, h2, h3, h4, h5, hgr⟩

end AIRLean.Overflow
