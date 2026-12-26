import AIRLean.Hazard.HazardRules

/-!
# Why an inter-dispatch finding is what it is

Human-readable reasons (`raceWhy`, `hostWhy`, `pairWhy`) with soundness (`raceWhy_holds`,
`hostWhy_holds`) and completeness (`raceWhy_some`, `hostWhy_some`).
-/

namespace AIRLean.HazardRules
open AIRLean.CmdOrder

/-! ## dispatch-race -/

inductive RaceWhy where
  | trackedBlits | trackedBlitDispatch | trackedDispatches | unmeasuredRel | mlx | mtl4
  | opaquePass | unknownQueue | twoBlits | blitAhead | icb | cyclic | nonMonotonicEvent
  deriving DecidableEq, Repr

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

def raceWhyTrace (t : Trace) (acyclic : Bool) : Option RaceWhy :=
  if !acyclic then some .cyclic
  else if !eventsMonotonicB t then some .nonMonotonicEvent
  else none

def raceWhy (ws : List Byte) (a b : Op) (r : Rel) (v : Verdict) (acyclic : Bool := true) :
    Option RaceWhy :=
  let ba := cx.blits.contains a.n
  let bb := cx.blits.contains b.n
  let crossM4 := r == .crossCB || r == .crossQueue || r == .crossEncoderMtl4
  let unm := unmeasured t cx a b r
  if v != .unordered || !ws.any (fun x => x.backs.isSome) then none
  else if r == .crossQueueTracked then
    some (if ba && bb then .trackedBlits else if ba || bb then .trackedBlitDispatch else .trackedDispatches)
  else if !measured r .raw then some .unmeasuredRel
  else if crossM4 && !t.mlx.isEmpty then some .mlx
  else if mtl4Unmeasured t cx a b r then some .mtl4
  else if crossM4 && cx.opaquePass then some .opaquePass
  else if r == .crossQueue && !(knownQueue t a && knownQueue t b) then some .unknownQueue
  else if ba && bb then some .twoBlits
  else if unm && r == .crossCB then some .blitAhead
  else if unm then some .icb
  else raceWhyTrace t acyclic

theorem measured_dir (r : Rel) (d : Dir) : measured r d = measured r .raw := by
  cases r <;> cases d <;> rfl

theorem unmeasured_eq (a b : Op) (r : Rel) : unmeasured t cx a b r =
    (((r == .crossCB || r == .crossQueue || r == .crossEncoderMtl4) && !t.mlx.isEmpty) ||
      mtl4Unmeasured t cx a b r ||
      ((r == .crossCB || r == .crossQueue || r == .crossEncoderMtl4) && cx.opaquePass) ||
      (r == .crossQueue && !(knownQueue t a && knownQueue t b)) ||
      (cx.blits.contains a.n && cx.blits.contains b.n) ||
      (r == .crossCB && cx.blits.contains a.n != cx.blits.contains b.n && blitFirst t cx a b) ||
      (r == .concurrent && icbAfterDirect t cx a b)) := rfl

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

private theorem ite_some_eq {α : Type} {p : Prop} [Decidable p] {a : α} {b : Option α} {w : α}
    (h : (if p then some a else b) = some w) : (p ∧ w = a) ∨ (¬ p ∧ b = some w) := by
  split at h <;> simp_all

private theorem ite_some_isSome {α : Type} {p : Prop} [Decidable p] {a : α} {b : Option α}
    (h : ¬ p → b.isSome) : (if p then some a else b).isSome := by
  split <;> simp_all

theorem raceWhy_holds {ws : List Byte} {a b : Op} {r : Rel} {v : Verdict} {acyclic : Bool} {w : RaceWhy}
    (h : raceWhy t cx ws a b r v acyclic = some w) :
    v = .unordered ∧ (∃ x ∈ ws, x.backs.isSome) ∧ w.Holds t cx a b r acyclic := by
  unfold raceWhy at h; dsimp only at h
  split at h; · cases h
  rename_i h0
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false, not_or,
    Classical.not_not, Bool.not_eq_true, Classical.not_forall, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at h0
  refine ⟨h0.1, by obtain ⟨x, hx, hs⟩ := h0.2; exact ⟨x, hx, by cases hc : x.backs with | none => exact absurd hc hs | some _ => rfl⟩, ?_⟩
  rcases ite_some_eq h with ⟨h1, rfl⟩ | ⟨h1, h⟩
  · cases hA : cx.blits.contains a.n <;> cases hB : cx.blits.contains b.n <;> simp_all [RaceWhy.Holds]
  rcases ite_some_eq h with ⟨h2, rfl⟩ | ⟨h2, h⟩
  · intro d; rw [measured_dir]; grind
  rcases ite_some_eq h with ⟨h3, rfl⟩ | ⟨h3, h⟩; · simp_all [RaceWhy.Holds, or_assoc]
  rcases ite_some_eq h with ⟨h4, rfl⟩ | ⟨h4, h⟩; · exact h4
  rcases ite_some_eq h with ⟨h5, rfl⟩ | ⟨h5, h⟩; · simp_all [RaceWhy.Holds, or_assoc]
  rcases ite_some_eq h with ⟨h6, rfl⟩ | ⟨h6, h⟩; · simp_all [RaceWhy.Holds]
  rcases ite_some_eq h with ⟨h7, rfl⟩ | ⟨h7, h⟩; · simp_all [RaceWhy.Holds]
  rcases ite_some_eq h with ⟨h8, rfl⟩ | ⟨h8, h⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h8; obtain ⟨hun, rfl⟩ := h8
    rw [unmeasured_eq] at hun; simp_all [RaceWhy.Holds]; grind
  rcases ite_some_eq h with ⟨h9, rfl⟩ | ⟨h9, h⟩
  · have h9' := h9; rw [unmeasured_eq] at h9; cases r <;> simp_all [RaceWhy.Holds] <;> grind
  unfold raceWhyTrace at h
  rcases ite_some_eq h with ⟨hac, rfl⟩ | ⟨_, h⟩; · simp_all [RaceWhy.Holds]
  rcases ite_some_eq h with ⟨hmo, rfl⟩ | ⟨_, h⟩; · simp_all [RaceWhy.Holds]
  cases h

theorem raceWhy_some {ix : Index} {gt gf : Graph} {ws : List Byte} {a b : Op} {u : Nat}
    {v : Verdict} {r : Rel} (hix : ix.eventsMonotonic = eventsMonotonicB t)
    (h : raceTier t ix gt gf cx ws a b u = .ok (v, r, .suspect))
    (hv : v = .unordered) (hb : ∃ x ∈ ws, x.backs.isSome) :
    (raceWhy t cx ws a b r v gf.acyclic).isSome := by
  unfold raceTier at h; rw [hix] at h
  cases hf : verdictFast t ix gt gf a b u with
  | error _ => simp [hf, bind, Except.bind] at h
  | ok v' =>
    simp only [hf, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hr, ht⟩ := h; subst hv hr
    obtain ⟨x, hx, hs⟩ := hb; obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    have hany : (ws.any fun x => x.backs.isSome) = true := List.any_eq_true.mpr ⟨x, hx, hs⟩
    have hdisj : measured (relation t a b u) .raw = true →
        unmeasured t cx a b (relation t a b u) = true ∨ gf.acyclic = false ∨ eventsMonotonicB t = false := by
      intro hm
      have hok : (ws.any fun x => match x.backs with | some d => measured (relation t a b u) d | none => false) = true :=
        List.any_eq_true.mpr ⟨x, hx, by rw [hd]; dsimp only; rw [measured_dir]; exact hm⟩
      grind
    unfold raceWhy
    simp only [hany, bne_self_eq_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
    repeat' (apply ite_some_isSome; intro)
    rename_i _ hm _ _ _ _ _ _ hun hac hmo
    have := hdisj (by grind); grind

end Race

/-! ## host-race -/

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

private abbrev ownEventP (c : Nat) : Prop :=
  (∃ g ∈ t.signals, g.cb = c) ∨ (∃ w ∈ t.waits, w.cb = c) ∨
    ((∃ g ∈ t.qSignals, ∀ ci ∈ (t.cb c).toList, ci.q = 0 ∨ g.q = 0 ∨ g.q = ci.q) ∨
     (∃ w ∈ t.qWaits, ∀ ci ∈ (t.cb c).toList, ci.q = 0 ∨ w.q = 0 ∨ w.q = ci.q))

private abbrev aheadEventP (c : Nat) : Prop :=
  ∃ w ∈ t.waits, w.cb ≠ c ∧ ∃ kx ∈ (queuedOf t w.cb).toList, ∃ k ∈ (queuedOf t c).toList, kx < k ∧
    ∀ cw ∈ (t.cb w.cb).toList, ∀ ci ∈ (t.cb c).toList, cw.q = 0 ∨ ci.q = 0 ∨ cw.q = ci.q

private abbrev laterEventP (c : Nat) : Prop :=
  ∃ g ∈ t.signals, g.cb ≠ c ∧ ∃ k ∈ (queuedOf t c).toList, ∃ kg ∈ (queuedOf t g.cb).toList, k < kg ∧
    ∀ cg ∈ (t.cb g.cb).toList, ∀ ci ∈ (t.cb c).toList, cg.q = 0 ∨ ci.q = 0 ∨ cg.q = ci.q

def hostWhy (x : Trap) : Option HostWhy :=
  if x.hit != 1 || hostTier t cx x != .suspect then none
  else if x.write = true then some .cpuWrote
  else if x.dispatch = false then some .blit
  else if ¬ (x.status = some 2 ∨ x.status = some 3) then some .status
  else if ownEventP t x.cb then some .ownEvent
  else if aheadEventP t x.cb then some .aheadEvent
  else if EventSync t x.cb then some .laterEvent
  else if t.mlx ≠ [] then some .mlx
  else if cx.efault = true then some .efault
  else if x.complete = false ∨ x.finS ≠ 1 then some .gpuValue
  else if x.inV ≠ 1 then some .before
  else if x.inD = x.finD then some .sameValue
  else if x.hostSync = true then some .hostSync
  else none

def HostWhy.Holds (x : Trap) : HostWhy → Prop
  | .cpuWrote => x.write = true
  | .blit => x.dispatch = false
  | .status => ¬ (x.status = some 2 ∨ x.status = some 3)
  | .ownEvent => ownEventP t x.cb
  | .aheadEvent => aheadEventP t x.cb
  | .laterEvent => laterEventP t x.cb
  | .mlx => t.mlx ≠ []
  | .efault => cx.efault = true
  | .gpuValue => x.complete = false ∨ x.finS ≠ 1
  | .before => x.inV ≠ 1
  | .sameValue => x.inD = x.finD
  | .hostSync => x.hostSync = true

theorem hostWhy_holds {x : Trap} {w : HostWhy} (h : hostWhy t cx x = some w) :
    x.hit = 1 ∧ hostTier t cx x = .suspect ∧ w.Holds t cx x := by
  unfold hostWhy at h
  by_cases h0 : (x.hit != 1 || hostTier t cx x != .suspect) = true
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at h0
  refine ⟨h0.1, h0.2, ?_⟩
  rcases ite_some_eq h with ⟨h1, rfl⟩ | ⟨_, h⟩; · exact h1
  rcases ite_some_eq h with ⟨h2, rfl⟩ | ⟨_, h⟩; · exact h2
  rcases ite_some_eq h with ⟨h3, rfl⟩ | ⟨_, h⟩; · exact h3
  rcases ite_some_eq h with ⟨h4, rfl⟩ | ⟨h4, h⟩; · exact h4
  rcases ite_some_eq h with ⟨h5a, rfl⟩ | ⟨h5a, h⟩; · exact h5a
  rcases ite_some_eq h with ⟨h5b, rfl⟩ | ⟨_, h⟩
  · rcases h5b with hE | hE | hE | hE | hE <;>
      first | exact hE | exact absurd (Or.inl hE) h4 | exact absurd (Or.inr (Or.inl hE)) h4 |
              exact absurd hE h5a | exact absurd (Or.inr (Or.inr hE)) h4
  repeat' (rcases ite_some_eq h with ⟨h', rfl⟩ | ⟨_, h⟩; · exact h')
  cases h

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
  rw [ite_eq_right (show ¬ (x.hit != 1 || hostTier t cx x != .suspect) = true by
    simp only [hx, h, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, not_false_eq_true])]
  repeat' (apply ite_some_isSome; intro)
  rename_i h1 h2 h3 _ _ h5b h6 h7 h8 h9 h10 h11
  exfalso; apply hB
  simp only [Bool.not_eq_true, Bool.not_eq_false, Decidable.not_not, not_or, ne_eq] at h1 h2 h6 h7 h8 h9 h11
  exact ⟨⟨hc, hd, hs, Decidable.not_not.mp h3⟩, ⟨h1, h2, hx, h8.1, h8.2, h9, h10, h11⟩, h5b, h6, h7⟩

end Host

/-! ## Candidate pairs -/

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

def pairWhy (r : Rel) : Except String Verdict → String
  | .ok .unordered => relWhy r
  | .ok .serialized => relWhy r ++ " (one command buffer had completed before the other was " ++
      "committed, so this run was serialised by timing)"
  | .ok .ordered => ""
  | .error e => s!"Lean did not decide their order ({e})"

end AIRLean.HazardRules
