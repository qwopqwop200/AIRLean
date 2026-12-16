import AIRLean.HazardRules

/-!
# Why an inter-dispatch finding is what it is

The texts `lake exe hazardcheck` puts in a finding's message, built here from the data the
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
  | opaquePass | unknownQueue | twoBlits | blitAhead | icb
  deriving DecidableEq, Repr

/-- The relation in words. -/
def relText : Rel → String
  | .concurrent => "concurrent-encoder" | .partialBarrier => "concurrent encoder partial barrier"
  | .crossEncoder => "cross encoder" | .crossCB => "cross-command-buffer"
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
  | .mtl4 => "Metal 4 ordering overlaps were not measured on Apple M4; races involving Metal 4 " ++
      "queues or operations stay SUSPECT"
  | .opaquePass => "the process runs an unrecorded render, acceleration-structure, resource-state, " ++
      "or ML pass whose fences or barriers may order the pair across encoders or command buffers"
  | .unknownQueue => "a command buffer of the pair was created outside the recorder's queue hooks: " ++
      "its queue is unknown, so a tracked buffer both bind may order them"
  | .blitAhead => "a dispatch in a later command buffer of the queue never overtook a blit ahead of " ++
      "it on Apple M4, docs/apple-gpu.md 6"
  | .icb => "an indirect command buffer command follows the earlier dispatch in its concurrent " ++
      "encoder: work after such a command never overlapped the dispatch on Apple M4, docs/apple-gpu.md 6"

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

/-- Why the pair `a`, `b` with relation `r`, verdict `v` and witness bytes `ws` is SUSPECT;
none when it is not unordered or no byte backs a direction (the access sets' own reason is in
the message then). -/
def raceWhy (ws : List Byte) (a b : Op) (r : Rel) (v : Verdict) : Option RaceWhy :=
  let ba := cx.blits.contains a.n
  let bb := cx.blits.contains b.n
  let cross := r == .crossCB || r == .crossQueue
  if v != .unordered || !ws.any (fun x => x.backs.isSome) then none
  else if r == .crossQueueTracked then
    some (if ba && bb then .trackedBlits else if ba || bb then .trackedBlitDispatch else .trackedDispatches)
  else if !measured r .raw then some .unmeasuredRel
  else if cross && !t.mlx.isEmpty then some .mlx
  else if (cross && cx.mtl4) || isMtl4 t a || isMtl4 t b then some .mtl4
  else if cross && cx.opaquePass then some .opaquePass
  else if r == .crossQueue && !(knownQueue t a && knownQueue t b) then some .unknownQueue
  else if ba && bb then some .twoBlits
  else if unmeasured t cx a b r && r == .crossCB then some .blitAhead
  else if unmeasured t cx a b r then some .icb
  else none

/-- `measured` does not depend on the direction. -/
theorem measured_dir (r : Rel) (d : Dir) : measured r d = measured r .raw := by
  cases r <;> cases d <;> rfl

/-- `unmeasured` in the terms of `raceWhy`. -/
theorem unmeasured_eq (a b : Op) (r : Rel) : unmeasured t cx a b r =
    (((r == .crossCB || r == .crossQueue) && !t.mlx.isEmpty) ||
      (((r == .crossCB || r == .crossQueue) && cx.mtl4) || isMtl4 t a || isMtl4 t b) ||
      ((r == .crossCB || r == .crossQueue) && cx.opaquePass) ||
      (r == .crossQueue && !(knownQueue t a && knownQueue t b)) ||
      (cx.blits.contains a.n && cx.blits.contains b.n) ||
      (r == .crossCB && cx.blits.contains a.n != cx.blits.contains b.n && blitFirst t cx a b) ||
      (r == .concurrent && icbAfterDirect t cx a b)) := rfl

/-- The fact each reason states. -/
def RaceWhy.Holds (a b : Op) (r : Rel) : RaceWhy → Prop
  | .trackedBlits => r = .crossQueueTracked ∧ cx.blits.contains a.n ∧ cx.blits.contains b.n
  | .trackedBlitDispatch => r = .crossQueueTracked ∧ cx.blits.contains a.n ≠ cx.blits.contains b.n
  | .trackedDispatches =>
    r = .crossQueueTracked ∧ cx.blits.contains a.n = false ∧ cx.blits.contains b.n = false
  | .unmeasuredRel => ∀ d, measured r d = false
  | .mlx => (r = .crossCB ∨ r = .crossQueue) ∧ t.mlx ≠ []
  | .mtl4 => ((r = .crossCB ∨ r = .crossQueue) ∧ cx.mtl4 = true) ∨ isMtl4 t a = true ∨ isMtl4 t b = true
  | .opaquePass => (r = .crossCB ∨ r = .crossQueue) ∧ cx.opaquePass = true
  | .unknownQueue => r = .crossQueue ∧ (knownQueue t a = false ∨ knownQueue t b = false)
  | .twoBlits => cx.blits.contains a.n ∧ cx.blits.contains b.n
  | .blitAhead => r = .crossCB ∧ cx.blits.contains a.n ≠ cx.blits.contains b.n ∧ blitFirst t cx a b
  | .icb => r = .concurrent ∧ icbAfterDirect t cx a b

/-- **Every reason given is true**: the pair is unordered, a witness byte backs a direction, and
the reason's fact holds. -/
theorem raceWhy_holds {ws : List Byte} {a b : Op} {r : Rel} {v : Verdict} {w : RaceWhy}
    (h : raceWhy t cx ws a b r v = some w) :
    v = .unordered ∧ (∃ x ∈ ws, x.backs.isSome) ∧ w.Holds t cx a b r := by
  unfold raceWhy at h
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
    exact ⟨x, hx, by cases hc : x.backs <;> simp_all⟩
  refine ⟨hv, hb', ?_⟩
  cases r <;> cases hA : cx.blits.contains a.n <;> cases hB : cx.blits.contains b.n <;>
    simp only [measured, beq_iff_eq, reduceCtorEq, Bool.false_or, Bool.or_false, Bool.true_or,
      Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false,
      ite_false, ite_true, hA, hB] at h <;>
    (repeat' split at h) <;> (try cases h) <;>
    simp_all [RaceWhy.Holds, unmeasured_eq, measured, or_assoc]

/-- **A SUSPECT unordered pair with a byte that backs a direction gets a reason.** -/
theorem raceWhy_some {ix : Index} {gt gf : Graph} {ws : List Byte} {a b : Op} {u : Nat}
    {v : Verdict} {r : Rel} (h : raceTier t ix gt gf cx ws a b u = .ok (v, r, .suspect))
    (hv : v = .unordered) (hb : ∃ x ∈ ws, x.backs.isSome) :
    (raceWhy t cx ws a b r v).isSome := by
  unfold raceTier at h
  cases hf : verdictFast t ix gt gf a b u with
  | error e => rw [hf] at h; cases h
  | ok v' =>
    rw [hf] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hr, ht⟩ := h
    subst hv hr
    obtain ⟨x, hx, hs⟩ := hb
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    -- a measured relation is measured in every direction: the pair is SUSPECT by `unmeasured`
    have hu : measured (relation t a b u) .raw = true → unmeasured t cx a b (relation t a b u) = true := by
      intro hm
      have hm' : measured (relation t a b u) d = true := by rw [measured_dir]; exact hm
      cases hun : unmeasured t cx a b (relation t a b u)
      · exfalso
        simp only [hun, Bool.not_false, Bool.and_true] at ht
        rw [ite_eq_right (by decide)] at ht
        split at ht
        · cases ht
        · rename_i hn
          exact hn (List.any_eq_true.mpr ⟨x, hx, by rw [hd]; exact hm'⟩)
      · rfl
    have hany : (ws.any fun x => x.backs.isSome) = true := List.any_eq_true.mpr ⟨x, hx, hs⟩
    unfold raceWhy
    simp only [hany, bne_self_eq_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
    split
    · simp
    split
    · simp
    · rename_i hm
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hm
      have := hu hm
      repeat' split
      all_goals simp_all

end Race

/-! ## host-race -/

/-- Why an exact host conflict is only SUSPECT, in the order of `hostTier`'s conditions. -/
inductive HostWhy where
  | cpuWrote | blit | status | ownEvent | aheadEvent | mlx | efault | gpuValue | before
  | sameValue | hostSync
  deriving DecidableEq, Repr

def HostWhy.text : HostWhy → String
  | .cpuWrote => "the value the CPU wrote is not recorded; it may equal the value already there"
  | .blit => "a blit's written value is compared with no recorded input"
  | .status => "the command buffer's status at the access is unknown"
  | .ownEvent => "the command buffer signals or waits for an event the CPU may synchronise with"
  | .aheadEvent => "a command buffer ahead of it in its queue waits for an event the CPU may " ++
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
  else if (∃ g ∈ t.signals, g.cb = x.cb) ∨ (∃ w ∈ t.waits, w.cb = x.cb) then some .ownEvent
  else if EventSync t x.cb then some .aheadEvent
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
  | .ownEvent => (∃ g ∈ t.signals, g.cb = x.cb) ∨ (∃ w ∈ t.waits, w.cb = x.cb)
  | .aheadEvent => ∃ w ∈ t.waits, w.cb ≠ x.cb ∧ ∃ kx ∈ (queuedOf t w.cb).toList,
      ∃ k ∈ (queuedOf t x.cb).toList, kx < k ∧
        ∀ c ∈ (t.cb w.cb).toList, ∀ ci ∈ (t.cb x.cb).toList, c.q = 0 ∨ ci.q = 0 ∨ c.q = ci.q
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
  by_cases h4 : (∃ g ∈ t.signals, g.cb = x.cb) ∨ (∃ w ∈ t.waits, w.cb = x.cb)
  · rw [ite_eq_left h4] at h; cases h; exact h4
  rw [ite_eq_right h4] at h
  by_cases h5 : EventSync t x.cb
  · rw [ite_eq_left h5] at h; cases h
    rcases h5 with hE | hE | hE
    · exact absurd (Or.inl hE) h4
    · exact absurd (Or.inr hE) h4
    · exact hE
  rw [ite_eq_right h5] at h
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
  by_cases h4 : (∃ g ∈ t.signals, g.cb = x.cb) ∨ (∃ w ∈ t.waits, w.cb = x.cb)
  · rw [ite_eq_left h4]; rfl
  rw [ite_eq_right h4]
  by_cases h5 : EventSync t x.cb
  · rw [ite_eq_left h5]; rfl
  rw [ite_eq_right h5]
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
  exact ⟨⟨hc, hd, hs, Decidable.not_not.mp h3⟩, ⟨h1, h2, hx, h8.1, h8.2, h9, h10, h11⟩, h5, h6, h7⟩

end Host

/-! ## Candidate pairs -/

/-- Why a candidate pair of relation `r` is not ordered (the Python `_WHY` texts it replaces). -/
def relWhy : Rel → String
  | .concurrent => "no buffer barrier between them in a concurrent encoder"
  | .partialBarrier => "the only memory barriers between them in a concurrent encoder cover " ++
      "textures / render targets or other resources, not this buffer"
  | .crossEncoder => "untracked buffer, cross encoder without fence, event or host sync"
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
