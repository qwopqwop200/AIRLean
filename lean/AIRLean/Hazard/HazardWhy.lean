import AIRLean.Hazard.HazardRules

/-!
# Why an inter-dispatch finding is what it is

The texts `lake exe airlean-bin hazardcheck` puts in a finding's message, built here from the data the
decision read, so that no explanation is composed apart from the decision:

* `raceWhy` / `hostWhy`: why a dispatch race or host race that `raceTier` / `hostTier` leaves
  SUSPECT is not DEFINITE, as a reason (`RaceWhy`, `HostWhy`) with its text. `raceWhy_holds`,
  `hostWhy_holds`: the fact each reason states (`Holds`) is true of the trace, the context, the
  observations, the relation and the verdict. `raceWhy_some`, `hostWhy_some`: a SUSPECT pair
  with a byte that backs a direction, or a SUSPECT exact host conflict, always gets a reason.
  What the texts add beyond `Holds` (the M4 measurements behind "never observed",
  docs/apple-gpu.md 6) is documentation.
* `pairWhy`: why a candidate pair is not ordered, from its relation (`relation`) and
  `verdictFast`'s verdict; a pair Lean did not decide says so.
-/

namespace AIRLean.HazardRules
open AIRLean.CmdOrder

/-! ## dispatch-race -/

/-- Why an unordered pair with a byte that backs a direction is only SUSPECT, in the order
`raceWhy` checks: tracked buffers across queues (two blits, a blit and a dispatch, two
dispatches), a relation never measured to overlap, then the cases of `unmeasured`. -/
inductive RaceWhy where
  | trackedBlits | trackedBlitDispatch | trackedDispatches | unmeasuredRel | mlx | mtl4
  | opaquePass | unknownQueue | twoBlits | blitAhead | icb | cyclic | nonMonotonicEvent
  deriving DecidableEq, Repr

/-- The relation in words. -/
def relText : Rel → String
  | .concurrent => "concurrent-encoder" | .partialBarrier => "concurrent encoder partial barrier"
  | .crossEncoder => "cross encoder" | .crossEncoderMtl4 => "Metal 4 cross-encoder"
  | .crossCB => "cross-command-buffer"
  | .crossQueue => "cross-queue" | .crossQueueTracked => "cross-queue-tracked"
  | .icbCall => "indirect command buffer call"

def RaceWhy.text (r : Rel) : RaceWhy → String
  | .trackedBlits | .twoBlits => "two blits without synchronisation were never measured on Apple M4"
  | .trackedBlitDispatch => "on tracked buffers across queues without synchronisation, a blit and a " ++
      "dispatch were stale in 1 to 50 of 50 runs on Apple M4, depending on which ran first and the " ++
      "direction, docs/apple-gpu.md 6; tracked pairs across queues stay SUSPECT"
  | .trackedDispatches => "on tracked buffers across queues without synchronisation, two dispatches " ++
      "were stale in only 1 of 50 runs on Apple M4, docs/apple-gpu.md 6"
  | .unmeasuredRel => relText r ++ " pairs of untracked buffers without synchronisation are " ++
      "unordered per the Metal spec but were never observed to overlap on Apple M4, docs/apple-gpu.md 6"
  | .mlx => "the process runs MLX fast-synch fence kernels, MLX_METAL_FAST_SYNCH=1: MLX's CPU " ++
      "stream also releases and polls their memory word, which the recording cannot show"
  | .mtl4 => "unmeasured Metal 4 ordering case (mixed Metal 3/4, Metal 4 blit or ICB, vis=0 or " ++
      "partial/mispositioned queue barrier or fence, or Metal 3 work alongside a Metal 4 queue); stays SUSPECT"
  | .opaquePass => "the process runs an unrecorded render, acceleration-structure, resource-state, " ++
      "or ML pass whose fences or barriers may order the pair across encoders or command buffers"
  | .unknownQueue => "a command buffer of the pair was created outside the recorder's queue hooks: " ++
      "its queue is unknown, so a tracked buffer both bind may order them"
  | .blitAhead => "a dispatch in a later command buffer of the queue never overtook a blit ahead of " ++
      "it on Apple M4, docs/apple-gpu.md 6"
  | .icb => "an indirect command buffer command follows the earlier dispatch in its concurrent " ++
      "encoder: work after such a command never overlapped the dispatch on Apple M4, docs/apple-gpu.md 6"
  | .cyclic => "the trace's synchronisation graph contains a cycle (deadlock or inconsistent ordering); stays SUSPECT"
  | .nonMonotonicEvent => "an event signal value decreased in the trace (e.g. a host reset); stays SUSPECT"

section Race
variable (t : Trace) (cx : Ctx)

/-- `o`'s command buffer is known, with a known queue (`unmeasured`'s `knownQ`). -/
def knownQueue (o : Op) : Bool := match t.cb o.cb with | some c => c.q != 0 | none => false

/-- The blit of the pair is in a command buffer queued before the other's, or a queue position
is unknown (`unmeasured`'s `ahead`). -/
def blitFirst (a b : Op) : Bool :=
  let (bl, ot) := if cx.blits.contains a.n then (a, b) else (b, a)
  match queuedOf t bl.cb, queuedOf t ot.cb with
  | some qb, some qo => decide (qb < qo)
  | _, _ => true

/-- The Metal 4 unmeasured guard of `unmeasured`: Metal 3 cross-CB/queue in a process with a
Metal 4 queue, mixed Metal 3/4 pairs, Metal 4 blits or ICBs, or a partial Metal 4 queue barrier. -/
def mtl4Unmeasured (a b : Op) (r : Rel) : Bool :=
  let cross := r == .crossCB || r == .crossQueue
  let m4a := isMtl4 t a
  let m4b := isMtl4 t b
  let bothM4 := m4a && m4b
  let anyM4 := m4a || m4b
  (cross && cx.mtl4 && !bothM4) || (m4a != m4b) ||
    (anyM4 && (cx.blits.contains a.n || cx.blits.contains b.n ||
      cx.icb.contains a.n || cx.icb.contains b.n)) ||
    (bothM4 && (partialMtl4QBarrier t a b || partialMtl4Fence t a b))

/-- Trace-level fallback reasons when a measured, non-`unmeasured` pair stays SUSPECT. -/
def raceWhyTrace (t : Trace) (acyclic : Bool) : Option RaceWhy :=
  if !acyclic then some .cyclic
  else if !eventsMonotonicB t then some .nonMonotonicEvent
  else none

/-- Why the pair `a`, `b` with relation `r`, verdict `v` and witness bytes `ws` is SUSPECT;
none when it is not unordered or no byte backs a direction (the access sets' own reason is in
the message then). -/
def raceWhy (ws : List Byte) (a b : Op) (r : Rel) (v : Verdict) (acyclic : Bool := true) :
    Option RaceWhy :=
  let ba := cx.blits.contains a.n
  let bb := cx.blits.contains b.n
  let crossM4 := r == .crossCB || r == .crossQueue || r == .crossEncoderMtl4
  if v != .unordered || !ws.any (fun x => x.backs.isSome) then none
  else if r == .crossQueueTracked then
    some (if ba && bb then .trackedBlits else if ba || bb then .trackedBlitDispatch else .trackedDispatches)
  else if !measured r .raw then some .unmeasuredRel
  else if crossM4 && !t.mlx.isEmpty then some .mlx
  else if mtl4Unmeasured t cx a b r then some .mtl4
  else if crossM4 && cx.opaquePass then some .opaquePass
  else if r == .crossQueue && !(knownQueue t a && knownQueue t b) then some .unknownQueue
  else if ba && bb then some .twoBlits
  else if unmeasured t cx a b r && r == .crossCB then some .blitAhead
  else if unmeasured t cx a b r then some .icb
  else raceWhyTrace t acyclic

/-- `measured` does not depend on the direction. -/
theorem measured_dir (r : Rel) (d : Dir) : measured r d = measured r .raw := by
  cases r <;> cases d <;> rfl

/-- `unmeasured` in the terms of `raceWhy`. -/
theorem unmeasured_eq (a b : Op) (r : Rel) : unmeasured t cx a b r =
    (((r == .crossCB || r == .crossQueue || r == .crossEncoderMtl4) && !t.mlx.isEmpty) ||
      mtl4Unmeasured t cx a b r ||
      ((r == .crossCB || r == .crossQueue || r == .crossEncoderMtl4) && cx.opaquePass) ||
      (r == .crossQueue && !(knownQueue t a && knownQueue t b)) ||
      (cx.blits.contains a.n && cx.blits.contains b.n) ||
      (r == .crossCB && cx.blits.contains a.n != cx.blits.contains b.n && blitFirst t cx a b) ||
      (r == .concurrent && icbAfterDirect t cx a b)) := rfl

/-- The fact each reason states. -/
def RaceWhy.Holds (a b : Op) (r : Rel) (acyclic : Bool := true) : RaceWhy → Prop
  | .trackedBlits => r = .crossQueueTracked ∧ cx.blits.contains a.n ∧ cx.blits.contains b.n
  | .trackedBlitDispatch => r = .crossQueueTracked ∧ cx.blits.contains a.n ≠ cx.blits.contains b.n
  | .trackedDispatches =>
    r = .crossQueueTracked ∧ cx.blits.contains a.n = false ∧ cx.blits.contains b.n = false
  | .unmeasuredRel => ∀ d, measured r d = false
  | .mlx => (r = .crossCB ∨ r = .crossQueue ∨ r = .crossEncoderMtl4) ∧ t.mlx ≠ []
  | .mtl4 => mtl4Unmeasured t cx a b r = true
  | .opaquePass => (r = .crossCB ∨ r = .crossQueue ∨ r = .crossEncoderMtl4) ∧ cx.opaquePass = true
  | .unknownQueue => r = .crossQueue ∧ (knownQueue t a = false ∨ knownQueue t b = false)
  | .twoBlits => cx.blits.contains a.n ∧ cx.blits.contains b.n
  | .blitAhead => r = .crossCB ∧ cx.blits.contains a.n ≠ cx.blits.contains b.n ∧ blitFirst t cx a b
  | .icb => r = .concurrent ∧ icbAfterDirect t cx a b
  | .cyclic => acyclic = false
  | .nonMonotonicEvent => eventsMonotonicB t = false

/-- **Every reason given is true**: the pair is unordered, a witness byte backs a direction, and
the reason's fact holds. -/
theorem raceWhy_holds {ws : List Byte} {a b : Op} {r : Rel} {v : Verdict} {acyclic : Bool} {w : RaceWhy}
    (h : raceWhy t cx ws a b r v acyclic = some w) :
    v = .unordered ∧ (∃ x ∈ ws, x.backs.isSome) ∧ w.Holds t cx a b r acyclic := by
  unfold raceWhy at h
  dsimp only at h
  split at h
  · cases h
  rename_i h0
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false,
    not_or, Classical.not_not] at h0
  obtain ⟨hv, hb⟩ := h0
  have hb' : ∃ x ∈ ws, x.backs.isSome := by
    simp only [Bool.not_eq_true, Classical.not_forall, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hb
    obtain ⟨x, hx, hs⟩ := hb
    exact ⟨x, hx, by cases hc : x.backs with | none => exact absurd hc hs | some _ => rfl⟩
  clear hb
  refine ⟨hv, hb', ?_⟩
  split at h
  · rename_i h1
    cases h; simp only [beq_iff_eq] at h1; subst h1
    cases hA : cx.blits.contains a.n <;> cases hB : cx.blits.contains b.n <;> simp_all [RaceWhy.Holds]
  split at h
  · rename_i h1 h2
    cases h; intro d; rw [measured_dir]; exact Bool.eq_false_iff.mpr (by simpa using h2)
  split at h
  · rename_i h1 h2 h3
    cases h; simp_all [RaceWhy.Holds, or_assoc]
  split at h
  · rename_i h1 h2 h3 h4
    cases h; exact h4
  split at h
  · rename_i h1 h2 h3 h4 h5
    cases h; simp_all [RaceWhy.Holds, or_assoc]
  split at h
  · rename_i h1 h2 h3 h4 h5 h6
    cases h; simp_all [RaceWhy.Holds]
  split at h
  · rename_i h1 h2 h3 h4 h5 h6 h7
    cases h; simp_all [RaceWhy.Holds]
  split at h
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at h8
    obtain ⟨hun, rfl⟩ := h8
    rw [unmeasured_eq] at hun
    simp_all [RaceWhy.Holds]
    rcases hun with ⟨ha, hb⟩ | h'
    · exact absurd hb (h7 ha)
    · exact h'
  split at h
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
    cases h
    have h9' := h9
    rw [unmeasured_eq] at h9
    cases r <;> simp_all [RaceWhy.Holds]
    · rcases h9 with ⟨ha, hb⟩ | h'
      · exact absurd hb (h7 ha)
      · exact h'
  · unfold raceWhyTrace at h
    split at h
    · rename_i hac; cases h; exact Bool.eq_false_iff.mpr (by simpa using hac)
    · split at h
      · rename_i _ hmo; cases h; exact Bool.eq_false_iff.mpr (by simpa using hmo)
      · cases h

/-- **A SUSPECT unordered pair with a byte that backs a direction gets a reason.** -/
theorem raceWhy_some {ix : Index} {gt gf : Graph} {ws : List Byte} {a b : Op} {u : Nat}
    {v : Verdict} {r : Rel} (hix : ix.eventsMonotonic = eventsMonotonicB t)
    (h : raceTier t ix gt gf cx ws a b u = .ok (v, r, .suspect))
    (hv : v = .unordered) (hb : ∃ x ∈ ws, x.backs.isSome) :
    (raceWhy t cx ws a b r v gf.acyclic).isSome := by
  unfold raceTier at h
  rw [hix] at h
  cases hf : verdictFast t ix gt gf a b u with
  | error e => rw [hf] at h; cases h
  | ok v' =>
    rw [hf] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hr, ht⟩ := h
    subst hv hr
    obtain ⟨x, hx, hs⟩ := hb
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    have hu : measured (relation t a b u) .raw = true →
        unmeasured t cx a b (relation t a b u) = true ∨ gf.acyclic = false ∨ eventsMonotonicB t = false := by
      intro hm
      have hm' : measured (relation t a b u) d = true := by rw [measured_dir]; exact hm
      cases hun : unmeasured t cx a b (relation t a b u)
      · cases hacyc : gf.acyclic
        · exact Or.inr (Or.inl rfl)
        · cases hmono : eventsMonotonicB t
          · exact Or.inr (Or.inr rfl)
          · exfalso
            simp only [hun, hacyc, hmono, Bool.not_false, Bool.and_true] at ht
            rw [ite_eq_right (by decide)] at ht
            split at ht
            · cases ht
            · rename_i hn
              exact hn (List.any_eq_true.mpr ⟨x, hx, by rw [hd]; exact hm'⟩)
      · exact Or.inl rfl
    have hany : (ws.any fun x => x.backs.isSome) = true := List.any_eq_true.mpr ⟨x, hx, hs⟩
    unfold raceWhy
    simp only [hany, bne_self_eq_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
    split
    · simp
    split
    · simp
    · rename_i hm
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hm
      have hdisj := hu hm
      clear hf ht
      repeat' split
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · rename_i _ _ _ _ _ _ h_un
        unfold raceWhyTrace
        rcases hdisj with hun | hacyc | hmono
        · exact absurd hun h_un
        · simp [hacyc]
        · cases h1 : !gf.acyclic <;> simp [hmono]

end Race

/-! ## host-race -/

/-- Why an exact host conflict is only SUSPECT, in the order of `hostTier`'s conditions. -/
inductive HostWhy where
  | cpuWrote | blit | status | ownEvent | aheadEvent | laterEvent | mlx | efault | gpuValue | before
  | sameValue | hostSync
  deriving DecidableEq, Repr

def HostWhy.text : HostWhy → String
  | .cpuWrote => "the value the CPU wrote is not recorded; it may equal the value already there"
  | .blit => "a blit's written value is compared with no recorded input"
  | .status => "the command buffer's status at the access is unknown"
  | .ownEvent => "the command buffer signals or waits for an event the CPU may synchronise with"
  | .aheadEvent => "a command buffer ahead of it in its queue waits for an event the CPU may " ++
      "synchronise with"
  | .laterEvent => "a command buffer behind it in its queue signals an event the CPU may " ++
      "synchronise with"
  | .mlx => "the process runs MLX fast-synch fence kernels, whose memory word the CPU also polls"
  | .efault => "a system call failed with EFAULT under the guard, so the run may have changed"
  | .gpuValue => "the value the GPU wrote is not known exactly"
  | .before => "the byte before the dispatch is not known"
  | .sameValue => "the GPU writes the value the byte already held"
  | .hostSync => "the kernel may hand data to the CPU through memory (atomics, fences, coherent " ++
      "or volatile accesses)"

section Host
variable (t : Trace) (cx : Ctx)

/-- Why the exact host conflict `x` (`hit = 1`) is SUSPECT; none when it is DEFINITE, not
SUSPECT, or not exact. -/
def hostWhy (x : Trap) : Option HostWhy :=
  if x.hit != 1 || hostTier t cx x != .suspect then none
  else if x.write = true then some .cpuWrote
  else if x.dispatch = false then some .blit
  else if ¬ (x.status = some 2 ∨ x.status = some 3) then some .status
  else if (∃ g ∈ t.signals, g.cb = x.cb) ∨ (∃ w ∈ t.waits, w.cb = x.cb) ∨
      ((∃ g ∈ t.qSignals, ∀ ci ∈ (t.cb x.cb).toList, ci.q = 0 ∨ g.q = 0 ∨ g.q = ci.q) ∨
       (∃ w ∈ t.qWaits, ∀ ci ∈ (t.cb x.cb).toList, ci.q = 0 ∨ w.q = 0 ∨ w.q = ci.q)) then some .ownEvent
  else if (∃ w ∈ t.waits, w.cb ≠ x.cb ∧ ∃ kx ∈ (queuedOf t w.cb).toList,
      ∃ k ∈ (queuedOf t x.cb).toList, kx < k ∧
        ∀ c ∈ (t.cb w.cb).toList, ∀ ci ∈ (t.cb x.cb).toList, c.q = 0 ∨ ci.q = 0 ∨ c.q = ci.q) then some .aheadEvent
  else if EventSync t x.cb then some .laterEvent
  else if t.mlx ≠ [] then some .mlx
  else if cx.efault = true then some .efault
  else if x.complete = false ∨ x.finS ≠ 1 then some .gpuValue
  else if x.inV ≠ 1 then some .before
  else if x.inD = x.finD then some .sameValue
  else if x.hostSync = true then some .hostSync
  else none

/-- The fact each reason states. -/
def HostWhy.Holds (x : Trap) : HostWhy → Prop
  | .cpuWrote => x.write = true
  | .blit => x.dispatch = false
  | .status => ¬ (x.status = some 2 ∨ x.status = some 3)
  | .ownEvent => (∃ g ∈ t.signals, g.cb = x.cb) ∨ (∃ w ∈ t.waits, w.cb = x.cb) ∨
      ((∃ g ∈ t.qSignals, ∀ ci ∈ (t.cb x.cb).toList, ci.q = 0 ∨ g.q = 0 ∨ g.q = ci.q) ∨
       (∃ w ∈ t.qWaits, ∀ ci ∈ (t.cb x.cb).toList, ci.q = 0 ∨ w.q = 0 ∨ w.q = ci.q))
  | .aheadEvent => ∃ w ∈ t.waits, w.cb ≠ x.cb ∧ ∃ kx ∈ (queuedOf t w.cb).toList,
      ∃ k ∈ (queuedOf t x.cb).toList, kx < k ∧
        ∀ c ∈ (t.cb w.cb).toList, ∀ ci ∈ (t.cb x.cb).toList, c.q = 0 ∨ ci.q = 0 ∨ c.q = ci.q
  | .laterEvent => ∃ g ∈ t.signals, g.cb ≠ x.cb ∧ ∃ k ∈ (queuedOf t x.cb).toList,
      ∃ kg ∈ (queuedOf t g.cb).toList, k < kg ∧
        ∀ cg ∈ (t.cb g.cb).toList, ∀ ci ∈ (t.cb x.cb).toList, cg.q = 0 ∨ ci.q = 0 ∨ cg.q = ci.q
  | .mlx => t.mlx ≠ []
  | .efault => cx.efault = true
  | .gpuValue => x.complete = false ∨ x.finS ≠ 1
  | .before => x.inV ≠ 1
  | .sameValue => x.inD = x.finD
  | .hostSync => x.hostSync = true

/-- **Every reason given is true**, of a SUSPECT exact conflict. -/
theorem hostWhy_holds {x : Trap} {w : HostWhy} (h : hostWhy t cx x = some w) :
    x.hit = 1 ∧ hostTier t cx x = .suspect ∧ w.Holds t cx x := by
  unfold hostWhy at h
  by_cases h0 : (x.hit != 1 || hostTier t cx x != .suspect) = true
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at h0
  refine ⟨h0.1, h0.2, ?_⟩
  by_cases h1 : x.write = true
  · rw [ite_eq_left h1] at h; cases h; exact h1
  rw [ite_eq_right h1] at h
  by_cases h2 : x.dispatch = false
  · rw [ite_eq_left h2] at h; cases h; exact h2
  rw [ite_eq_right h2] at h
  by_cases h3 : ¬ (x.status = some 2 ∨ x.status = some 3)
  · rw [ite_eq_left h3] at h; cases h; exact h3
  rw [ite_eq_right h3] at h
  by_cases h4 : (∃ g ∈ t.signals, g.cb = x.cb) ∨ (∃ w ∈ t.waits, w.cb = x.cb) ∨
      ((∃ g ∈ t.qSignals, ∀ ci ∈ (t.cb x.cb).toList, ci.q = 0 ∨ g.q = 0 ∨ g.q = ci.q) ∨
       (∃ w ∈ t.qWaits, ∀ ci ∈ (t.cb x.cb).toList, ci.q = 0 ∨ w.q = 0 ∨ w.q = ci.q))
  · rw [ite_eq_left h4] at h; cases h; exact h4
  rw [ite_eq_right h4] at h
  by_cases h5a : ∃ w ∈ t.waits, w.cb ≠ x.cb ∧ ∃ kx ∈ (queuedOf t w.cb).toList,
      ∃ k ∈ (queuedOf t x.cb).toList, kx < k ∧
        ∀ c ∈ (t.cb w.cb).toList, ∀ ci ∈ (t.cb x.cb).toList, c.q = 0 ∨ ci.q = 0 ∨ c.q = ci.q
  · rw [ite_eq_left h5a] at h; cases h; exact h5a
  rw [ite_eq_right h5a] at h
  by_cases h5b : EventSync t x.cb
  · rw [ite_eq_left h5b] at h; cases h
    rcases h5b with hE | hE | hE | hE | hE
    · exact absurd (Or.inl hE) h4
    · exact absurd (Or.inr (Or.inl hE)) h4
    · exact absurd hE h5a
    · exact hE
    · exact absurd (Or.inr (Or.inr hE)) h4
  rw [ite_eq_right h5b] at h
  by_cases h6 : t.mlx ≠ []
  · rw [ite_eq_left h6] at h; cases h; exact h6
  rw [ite_eq_right h6] at h
  by_cases h7 : cx.efault = true
  · rw [ite_eq_left h7] at h; cases h; exact h7
  rw [ite_eq_right h7] at h
  by_cases h8 : x.complete = false ∨ x.finS ≠ 1
  · rw [ite_eq_left h8] at h; cases h; exact h8
  rw [ite_eq_right h8] at h
  by_cases h9 : x.inV ≠ 1
  · rw [ite_eq_left h9] at h; cases h; exact h9
  rw [ite_eq_right h9] at h
  by_cases h10 : x.inD = x.finD
  · rw [ite_eq_left h10] at h; cases h; exact h10
  rw [ite_eq_right h10] at h
  by_cases h11 : x.hostSync = true
  · rw [ite_eq_left h11] at h; cases h; exact h11
  rw [ite_eq_right h11] at h
  cases h

/-- **A SUSPECT exact host conflict gets a reason.** -/
theorem hostWhy_some {x : Trap} (h : hostTier t cx x = .suspect) (hx : x.hit = 1) :
    (hostWhy t cx x).isSome := by
  have hA : ¬ (¬ CommittedBefore t x.cb x.n ∨ DoneBefore t x.cb x.n ∨ SeenByHost t x.op x.n ∨
      (∃ s ∈ x.status.toList, 4 ≤ s) ∨ (x.hit = 0 ∧ x.exactSet = true)) := by
    intro hA; unfold hostTier at h; rw [ite_eq_left hA] at h; cases h
  have hB : ¬ (Racing t x ∧ Exact x ∧ ¬ EventSync t x.cb ∧ t.mlx = [] ∧ cx.efault = false) := by
    intro hB; unfold hostTier at h; rw [ite_eq_right hA, ite_eq_left hB] at h; cases h
  simp only [not_or, Decidable.not_not] at hA
  obtain ⟨hc, hd, hs, -, -⟩ := hA
  unfold hostWhy
  have h0 : ¬ (x.hit != 1 || hostTier t cx x != .suspect) = true := by simp [hx, h]
  rw [ite_eq_right h0]
  by_cases h1 : x.write = true
  · rw [ite_eq_left h1]; rfl
  rw [ite_eq_right h1]
  by_cases h2 : x.dispatch = false
  · rw [ite_eq_left h2]; rfl
  rw [ite_eq_right h2]
  by_cases h3 : ¬ (x.status = some 2 ∨ x.status = some 3)
  · rw [ite_eq_left h3]; rfl
  rw [ite_eq_right h3]
  by_cases h4 : (∃ g ∈ t.signals, g.cb = x.cb) ∨ (∃ w ∈ t.waits, w.cb = x.cb) ∨
      ((∃ g ∈ t.qSignals, ∀ ci ∈ (t.cb x.cb).toList, ci.q = 0 ∨ g.q = 0 ∨ g.q = ci.q) ∨
       (∃ w ∈ t.qWaits, ∀ ci ∈ (t.cb x.cb).toList, ci.q = 0 ∨ w.q = 0 ∨ w.q = ci.q))
  · rw [ite_eq_left h4]; rfl
  rw [ite_eq_right h4]
  by_cases h5a : ∃ w ∈ t.waits, w.cb ≠ x.cb ∧ ∃ kx ∈ (queuedOf t w.cb).toList,
      ∃ k ∈ (queuedOf t x.cb).toList, kx < k ∧
        ∀ c ∈ (t.cb w.cb).toList, ∀ ci ∈ (t.cb x.cb).toList, c.q = 0 ∨ ci.q = 0 ∨ c.q = ci.q
  · rw [ite_eq_left h5a]; rfl
  rw [ite_eq_right h5a]
  by_cases h5b : EventSync t x.cb
  · rw [ite_eq_left h5b]; rfl
  rw [ite_eq_right h5b]
  by_cases h6 : t.mlx ≠ []
  · rw [ite_eq_left h6]; rfl
  rw [ite_eq_right h6]
  by_cases h7 : cx.efault = true
  · rw [ite_eq_left h7]; rfl
  rw [ite_eq_right h7]
  by_cases h8 : x.complete = false ∨ x.finS ≠ 1
  · rw [ite_eq_left h8]; rfl
  rw [ite_eq_right h8]
  by_cases h9 : x.inV ≠ 1
  · rw [ite_eq_left h9]; rfl
  rw [ite_eq_right h9]
  by_cases h10 : x.inD = x.finD
  · rw [ite_eq_left h10]; rfl
  rw [ite_eq_right h10]
  by_cases h11 : x.hostSync = true
  · rw [ite_eq_left h11]; rfl
  rw [ite_eq_right h11]
  exfalso
  apply hB
  simp only [Bool.not_eq_true, Bool.not_eq_false, Decidable.not_not, not_or, ne_eq] at h1 h2 h6 h7 h8 h9 h11
  exact ⟨⟨hc, hd, hs, Decidable.not_not.mp h3⟩, ⟨h1, h2, hx, h8.1, h8.2, h9, h10, h11⟩, h5b, h6, h7⟩

end Host

/-! ## Candidate pairs -/

/-- Why a candidate pair of relation `r` is not ordered (the Python `_WHY` texts it replaces). -/
def relWhy : Rel → String
  | .concurrent => "no buffer barrier between them in a concurrent encoder"
  | .partialBarrier => "the only memory barriers between them in a concurrent encoder cover " ++
      "textures / render targets or other resources, not this buffer"
  | .crossEncoder => "untracked buffer, cross encoder without fence, event or host sync"
  | .crossEncoderMtl4 => "Metal 4 cross-encoder without queue barrier, fence, event or host sync"
  | .crossCB => "untracked buffer, cross command buffer without fence, event or host sync"
  | .crossQueue => "untracked buffer, cross queue without fence, event or host sync"
  | .crossQueueTracked => "tracked buffer, cross queue without fence, event or host sync"
  | .icbCall => "commands of one executeCommandsInBuffer call without setBarrier between them: " ++
      "they run concurrently, in a serial encoder too"

/-- The text of a candidate pair of relation `r` with `verdictFast`'s answer `v`: the relation's
for an unordered pair, with the timing note for a serialized one; a pair Lean did not decide
(budget, a trace it cannot trust) says so, and claims nothing about its order. -/
def pairWhy (r : Rel) : Except String Verdict → String
  | .ok .unordered => relWhy r
  | .ok .serialized => relWhy r ++ " (one command buffer had completed before the other was " ++
      "committed, so this run was serialised by timing)"
  | .ok .ordered => ""
  | .error e => s!"Lean did not decide their order ({e})"

end AIRLean.HazardRules
