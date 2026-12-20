/-!
# Ordering of GPU commands: the hazard checker's "unordered"

`airlean/hazard/` reports a `dispatch-race` when two GPU operations touch one buffer and
nothing the program did orders them. A false "unordered" is a false positive, so the direction
that matters is: **every ordering the program can rely on is found by the checker**.

This file states the checker's rules as Lean definitions (first written as mirrors of the
Python checker, `Order` (retired), whose names the doc strings keep; `lake exe airlean-bin hazardcheck` now
decides with them): fences (call order and queue order), shared events through one node per signalled
value (chained downwards in the forward order, exact in the reverse one), MLX fast-synch fence
kernels, tracked-resource pass edges in queue order, host synchronisation as a step of any chain
(host steps: each commit and `setSignaledValue:`), the reverse check (the later-encoded
operation may run first) with its cheap pre-test (`MayReachR`), and the "-serialized"
outcome for completions only the recorder saw. `verdict` is the checker's answer for a pair.
It defines the orderings a program can rely on (`SpecE`, `OpE`) and proves:

* `tracked_closure` — the checker's tracked-resource edges (last writer and readers since, per
  queue and buffer, in queue order) reach every pair of passes Metal's hazard tracking orders.
* `checker_complete` — every chain of spec edges from `a` to `b` is found by the checker's
  search (`ReachR`), in the forward graph and in the reverse one, under the hypotheses below.
* `ordered_complete` — a chain of program-visible synchronisation in either direction makes
  `verdict` "ordered".
* `definite_sound`: a pair whose `verdict` is "unordered" (the
  only verdict that can become DEFINITE) is ordered by no spec chain in either direction, even
  one through completions only the recorder saw.

`hazardcheck` decides with `CmdOrderFast.verdictFast`, which says "unordered" only when
`verdict` does (`verdictFast_sound`).

## Model
Command buffers (`CBInfo`: queue, commit / host-observed completion / recorder-observed
completion / explicit enqueue positions), encoders (`EncInfo`: command buffer, position, compute
or blit, serial or concurrent), operations (`Op`: position, encoder, command buffer, bound buffer
uids), memory barriers, fence updates and waits, event signals and waits, host event reads and
sets, MLX fence kernels. Positions are the recorder's per-process event counter `n` (call order).

## Assumptions behind `SpecE` (what Metal orders)
* fences are evaluated at encoder boundaries (an update anywhere in E1 orders all of E1 before
  every encoder that waits later in call order, or whose command buffer is behind E1's in the
  queue: enqueued or committed later);
* the values an event (or an MLX fence word) is set to rise over time, so a wait for `w` is
  released by the signal of the least value `≥ w` set on it (`Releases false`); the checker's
  forward search is more generous (any value `≥ w`);
* tracked resources: two passes of one queue that bind the same tracked buffer, one at an
  argument that may be written, are ordered in queue order (MEASURED, `hazards.tracked_pass_edge`);
* a command buffer whose completion was seen (`tm`: by the program, or also by the recorder) is
  ordered before every host step after that (a commit, whose command buffer and signals follow;
  a `setSignaledValue:`, whose value releases waits);
* inside an encoder: serial compute encoders and blit encoders order their commands, concurrent
  compute encoders only across a memory barrier that covers the buffer; the commands one
  `executeCommandsInBuffer` call runs (`InCall`) only across a barrier (an indirect command's
  `setBarrier`), in a serial encoder too (MEASURED, `hazards.ordering_icb`: 50 of 50 runs
  overlapped; separate calls never did).
Orderings that are not in Metal's contract but were observed on M4 (encoders of one command
buffer, partial barriers, tracked buffers across queues) are not spec edges; the checker reports
such pairs as SUSPECT only.
-/

namespace AIRLean.CmdOrder

/-! ## Relations -/

/-- Reflexive-transitive closure (tail form). -/
inductive Star {β : Type} (r : β → β → Prop) : β → β → Prop
  | refl (b : β) : Star r b b
  | tail {a b c : β} : Star r a b → r b c → Star r a c

/-- Transitive closure (tail form). -/
inductive Plus {β : Type} (r : β → β → Prop) : β → β → Prop
  | single {a b : β} : r a b → Plus r a b
  | tail {a b c : β} : Plus r a b → r b c → Plus r a c

theorem Star.trans {β : Type} {r : β → β → Prop} {a b c : β}
    (h1 : Star r a b) (h2 : Star r b c) : Star r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Star.tail ih hs

theorem Plus.trans {β : Type} {r : β → β → Prop} {a b c : β}
    (h1 : Plus r a b) (h2 : Plus r b c) : Plus r a c := by
  induction h2 with
  | single hs => exact Plus.tail h1 hs
  | tail _ hs ih => exact Plus.tail ih hs

theorem Star.single {β : Type} {r : β → β → Prop} {a b : β} (h : r a b) : Star r a b :=
  Star.tail (Star.refl a) h

theorem Star.mono {β : Type} {r s : β → β → Prop} (hrs : ∀ a b, r a b → s a b) {a b : β}
    (h : Star r a b) : Star s a b := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih => exact Star.tail ih (hrs _ _ hs)

theorem Star.head_cases {β : Type} {r : β → β → Prop} {a c : β} (h : Star r a c) :
    a = c ∨ ∃ b, r a b ∧ Star r b c := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    rcases ih with rfl | ⟨b, hab, hb⟩
    · exact Or.inr ⟨_, hs, Star.refl _⟩
    · exact Or.inr ⟨b, hab, Star.tail hb hs⟩

/-! ## Trace model (`hazard.Trace`, `hazard.load_traces`) -/

/-- A command buffer (`Trace.cbs` entry). `q = 0`: queue unknown (the Python's falsy `q`). -/
structure CBInfo where
  q : Nat
  commit : Option Nat
  host : Option Nat       -- the program saw it complete (`host_wait`)
  complete : Option Nat   -- the recorder's completion handler ran (`complete`)
  enqueue : Option Nat    -- an explicit `enqueue`
  mtl4 : Bool := false
  deriving DecidableEq

/-- `Trace.queued`: the command buffer's position in its queue, its explicit enqueue, else its
commit. -/
def CBInfo.queued (c : CBInfo) : Option Nat :=
  match c.enqueue with
  | some k => some k
  | none => c.commit

/-- An encoder (`Trace.encs` entry). -/
structure EncInfo where
  cb : Nat
  n : Nat
  compute : Bool          -- kind == "compute"
  concurrent : Bool
  mtl4 : Bool := false
  deriving DecidableEq

/-- Compute, blit, and ML stage bits (`MTLStageDispatch`, `MTLStageBlit`,
`MTLStageMachineLearning`), and Metal 4 cache-flushing visibility bits
(`MTL4VisibilityOptionDevice | MTL4VisibilityOptionResourceAlias`). -/
def stageDispatch : Nat := 1 <<< 27
def stageBlit : Nat := 1 <<< 28
def stageML : Nat := 1 <<< 30
def stageCompute : Nat := stageDispatch ||| stageBlit
def visDevice : Nat := 1 ||| 2

/-- A GPU operation (`hazard.Op`). `stage`: `MTLStages` bit of this operation (dispatch, blit,
or ML; defaults to `stageDispatch` for legacy JSON without stage info). -/
structure Op where
  n : Nat
  enc : Nat
  cb : Nat
  bufs : List Nat         -- uids of the bound buffers
  stage : Nat := stageDispatch
  deriving DecidableEq

/-- A memory barrier event. For Metal 3 (`m4 = false`): `buffers` (no resource list and scope
includes `MTLBarrierScopeBuffers`), `textures` (no resource list and scope includes
`MTLBarrierScopeTextures`), or `res` (resource list). For Metal 4 (`m4 = true`):
stage-exact, visibility-aware `barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions:`. -/
structure Barrier where
  enc : Nat
  n : Nat
  buffers : Bool
  res : List Nat
  m4 : Bool := false
  after : Nat := 0
  before : Nat := 0
  vis : Nat := 0
  textures : Bool := false
  deriving DecidableEq

/-- Whether a Metal 4 barrier flushes device/alias caches (`vis` includes Device or ResourceAlias). -/
def Barrier.visOk (br : Barrier) : Bool := (br.vis &&& visDevice) != 0

/-- A fence update or wait (`Trace.fence_updates`, `Trace.fence_waits`). `stages = none` for
Metal 3 encoder-wide fences; `stages = some s` for Metal 4 stage- and position-exact fences. -/
structure FenceEv where
  n : Nat
  enc : Nat
  fence : Nat
  stages : Option Nat := none
  deriving DecidableEq

/-- Whether fence update `u` covers operation `a` in its encoder (`a.n < u.n` and matching
stage for Metal 4; always true for Metal 3). -/
def FenceEv.coversUpd (u : FenceEv) (a : Op) : Bool :=
  match u.stages with
  | none => true
  | some s => decide (a.n < u.n) && (s &&& a.stage) != 0

/-- Whether fence wait `w` covers operation `b` in its encoder (`w.n < b.n` and matching stage
for Metal 4; always true for Metal 3). -/
def FenceEv.coversWait (w : FenceEv) (b : Op) : Bool :=
  match w.stages with
  | none => true
  | some s => decide (w.n < b.n) && (s &&& b.stage) != 0

/-- An event signal or wait encoded in a command buffer (`Trace.signals`, `Trace.waits`). -/
structure EvCmd where
  n : Nat
  cb : Nat
  ev : Nat
  v : Nat
  deriving DecidableEq

/-- The host read (`Trace.host_events`) or set (`Trace.host_signals`) an event value. -/
structure HostEv where
  n : Nat
  ev : Nat
  v : Nat
  deriving DecidableEq

/-- An MLX fast-synch fence kernel (`fence_kernels`): its encoder, `fence_update` or
`fence_wait`, the fence buffer, the value (`none`: unknown), and optional event position `n`. -/
structure Mlx where
  enc : Nat
  upd : Bool
  fence : Option Nat
  v : Option Nat
  n : Option Nat := none
  deriving DecidableEq

/-- One `executeCommandsInBuffer` call: its encoder and the positions of its first and last
command (`icb_call` on the recorder's dispatch events). -/
structure IcbCall where
  enc : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq

/-- A Metal 4 queue-level barrier (`q_barrier` event): consumer (`barrierAfterQueueStages:`)
or producer (`barrierAfterStages:beforeQueueStages:`). -/
structure QBarrier where
  enc : Nat
  cb : Nat
  n : Nat
  isProducer : Bool
  after : Nat
  before : Nat
  vis : Nat
  deriving DecidableEq

/-- Whether a Metal 4 queue barrier flushes caches (`Device` or `ResourceAlias`). -/
def QBarrier.visOk (qb : QBarrier) : Bool := (qb.vis &&& visDevice) != 0

def QBarrier.effective (qb : QBarrier) : Bool :=
  qb.visOk && (qb.after &&& stageCompute) != 0 && (qb.before &&& stageCompute) != 0

/-- A Metal 4 queue-level event signal or wait (`q_signal`, `q_wait`). -/
structure QEvCmd where
  n : Nat
  q : Nat
  ev : Nat
  v : Nat
  deriving DecidableEq

/-- One process image's ordering trace. -/
structure Trace where
  cbs : List (Nat × CBInfo)
  encs : List (Nat × EncInfo)
  ops : List Op
  barriers : List Barrier
  untracked : Nat → Bool
  fenceUpd : List FenceEv
  fenceWait : List FenceEv
  signals : List EvCmd
  waits : List EvCmd
  hostEv : List HostEv
  hostSig : List HostEv
  mlx : List Mlx
  calls : List IcbCall := []
  qBarriers : List QBarrier := []
  qSignals : List QEvCmd := []
  qWaits : List QEvCmd := []
  isTex : Nat → Bool := fun _ => false

/-- Whether a Metal 3 barrier's scope covers resource `u` (`MTLBarrierScopeTextures` for
non-buffer-backed textures, `MTLBarrierScopeBuffers` for buffers). -/
def Barrier.coversScope (t : Trace) (br : Barrier) (u : Nat) : Bool :=
  if t.isTex u then br.textures else br.buffers

def Trace.cb (t : Trace) (c : Nat) : Option CBInfo := t.cbs.lookup c
def Trace.enc (t : Trace) (e : Nat) : Option EncInfo := t.encs.lookup e

theorem lookup_mem {β : Type} : ∀ (l : List (Nat × β)) (k : Nat) (v : β),
    l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k', v') :: l, k, v, h => by
    rw [List.lookup_cons] at h
    by_cases hk : k = k'
    · subst hk; simp at h; subst h; exact List.mem_cons_self
    · have : (k == k') = false := by simp [hk]
      rw [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem l k v h)

/-- The least element of `l` that is `≥ w`. -/
def least : List Nat → Nat → Option Nat
  | [], _ => none
  | v :: l, w =>
    if w ≤ v then
      match least l w with
      | some u => some (min u v)
      | none => some v
    else least l w

theorem least_ne_none (w : Nat) : ∀ (l : List Nat), (∃ y ∈ l, w ≤ y) → least l w ≠ none
  | [], ⟨_, hy, _⟩ => absurd hy List.not_mem_nil
  | z :: l, ⟨y, hy, hwy⟩ => by
    unfold least
    split
    · split <;> simp
    · rename_i hz
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hwy hz
      · exact least_ne_none w l ⟨y, hy, hwy⟩

theorem least_spec : ∀ (l : List Nat) (w v : Nat), least l w = some v →
    v ∈ l ∧ w ≤ v ∧ ∀ u ∈ l, w ≤ u → v ≤ u
  | [], _, _, h => by simp [least] at h
  | x :: l, w, v, h => by
    unfold least at h
    split at h
    · rename_i hx
      split at h
      · rename_i u hu
        obtain ⟨hu1, hu2, hu3⟩ := least_spec l w u hu
        cases h
        refine ⟨?_, Nat.le_min.mpr ⟨hu2, hx⟩, fun y hy hwy => ?_⟩
        · rcases Nat.le_total u x with h | h
          · rw [Nat.min_eq_left h]; exact List.mem_cons_of_mem _ hu1
          · rw [Nat.min_eq_right h]; exact List.mem_cons_self
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact Nat.min_le_right _ _
          · exact Nat.le_trans (Nat.min_le_left _ _) (hu3 y hy hwy)
      · rename_i hn
        cases h
        refine ⟨List.mem_cons_self, hx, fun y hy hwy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact absurd hn (least_ne_none w l ⟨y, hy, hwy⟩)
    · rename_i hx
      obtain ⟨h1, h2, h3⟩ := least_spec l w v h
      refine ⟨List.mem_cons_of_mem _ h1, h2, fun y hy hwy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hwy hx
      · exact h3 y hy hwy

theorem least_exists : ∀ (l : List Nat) (w v : Nat), v ∈ l → w ≤ v →
    ∃ m, least l w = some m
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | x :: l, w, v, h, hwv => by
    unfold least
    split
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rename_i hx
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hwv hx
      · exact least_exists l w v h hwv

section Checker
variable (t : Trace) (mw : Op → Nat → Bool)

/-! ## The checker (`Order`) -/

/-- `Trace.queued` of command buffer `c` (none: unknown or never committed). -/
def queuedOf (c : Nat) : Option Nat := (t.cb c).bind CBInfo.queued

/-- The queue position of encoder `e`'s command buffer. -/
def encQueued (e : Nat) : Option Nat := (t.enc e).bind fun i => queuedOf t i.cb

/-- Encoders `e1` and `e2` may run on the same command queue (`q = 0` or missing: unknown). -/
def sameQueueEnc (e1 e2 : Nat) : Bool :=
  match (t.enc e1).bind fun i => t.cb i.cb, (t.enc e2).bind fun i => t.cb i.cb with
  | some c1, some c2 => c1.q == 0 || c2.q == 0 || c1.q == c2.q
  | _, _ => true

/-- Ordering check for a fence update `u` and wait `w`: when `u.enc` and `w.enc` belong to
different command buffers with known queue positions (`queuedOf`), require `k1 < k2` (so a
cross-CB fence cannot order a later-queued CB before an earlier-queued CB even if encoded
earlier); otherwise fall back to call order `u.n < w.n`. -/
def fenceOrder (u w : FenceEv) : Bool :=
  match t.enc u.enc, t.enc w.enc with
  | some i1, some i2 =>
    if i1.cb != i2.cb then
      match queuedOf t i1.cb, queuedOf t i2.cb with
      | some k1, some k2 => decide (k1 < k2)
      | _, _ => decide (u.n < w.n)
    else decide (u.n < w.n)
  | _, _ => decide (u.n < w.n)

/-- `Order._build`, Metal 3 fences: an encoder-wide update of `f` anywhere in `e1`
(`stages = none`), a wait for `f` in `e2` (`stages = none`) on the same (or unknown) command
queue, ordered by `fenceOrder`. Metal 4 stage/position-exact fences (`stages = some _`) are
handled by `M4Ord`. -/
def FenceE (e1 e2 : Nat) : Prop :=
  e1 ≠ e2 ∧ sameQueueEnc t e1 e2 = true ∧ ∃ u ∈ t.fenceUpd, ∃ w ∈ t.fenceWait,
    u.stages = none ∧ w.stages = none ∧ u.enc = e1 ∧ w.enc = e2 ∧ u.fence = w.fence ∧
    fenceOrder t u w = true

/-- `vals` in `Order._build`: the values event `ev` is signalled or set to. -/
def vals (ev : Nat) : List Nat :=
  (t.signals.filter (·.ev == ev)).map (·.v) ++
    (t.hostSig.filter (·.ev == ev)).map (·.v) ++
    (t.qSignals.filter (·.ev == ev)).map (·.v)

/-- A value `v` set on an event (or MLX fence word) whose set values are `l` releases a wait
for `w`: generously any `v ≥ w` (`bv`, the forward order), else only the least set value
`≥ w` (the former `Order(by_value=False)`). -/
def Releases (bv : Bool) (l : List Nat) (v w : Nat) : Prop :=
  (bv = true ∧ w ≤ v) ∨ (bv = false ∧ least l w = some v)

/-- `e` is an encoder of command buffer `c` created before position `n`. -/
def EncBefore (e c n : Nat) : Prop := ∃ i ∈ (t.enc e).toList, i.cb = c ∧ i.n < n

/-- `e` is an encoder of command buffer `c` created after position `n`. -/
def EncAfter (e c n : Nat) : Prop := ∃ i ∈ (t.enc e).toList, i.cb = c ∧ n < i.n

/-- `e` belongs to a command buffer committed on queue `q` before position `n`. -/
def EncBeforeQ (e q n : Nat) : Prop :=
  q ≠ 0 ∧ ∃ i ∈ (t.enc e).toList, ∃ c ∈ (t.cb i.cb).toList, c.q = q ∧ ∃ k ∈ c.commit.toList, k < n

/-- `e` belongs to a command buffer committed on queue `q` after position `n`. -/
def EncAfterQ (e q n : Nat) : Prop :=
  q ≠ 0 ∧ ∃ i ∈ (t.enc e).toList, ∃ c ∈ (t.cb i.cb).toList, c.q = q ∧ ∃ k ∈ c.commit.toList, n < k

/-- Encoder `e1` precedes `e2` on the same command buffer or on an earlier-queued command buffer
of the same known queue (`CBInfo.queued`: explicit enqueue if present, else commit). -/
def PriorEnc (e1 e2 : Nat) : Prop :=
  e1 ≠ e2 ∧ ∃ i1 ∈ (t.enc e1).toList, ∃ i2 ∈ (t.enc e2).toList,
    (i1.cb = i2.cb ∧ i1.n < i2.n) ∨
    (∃ c1 ∈ (t.cb i1.cb).toList, ∃ c2 ∈ (t.cb i2.cb).toList,
      c1.q ≠ 0 ∧ c1.q = c2.q ∧ ∃ k1 ∈ c1.queued.toList, ∃ k2 ∈ c2.queued.toList, k1 < k2)

instance decPriorEnc (e1 e2 : Nat) : Decidable (PriorEnc t e1 e2) := by
  unfold PriorEnc; infer_instance

/-- Operation `o` belongs to a Metal 4 command buffer or encoder. -/
def isMtl4 (o : Op) : Bool := (t.cb o.cb).any (·.mtl4) || (t.enc o.enc).any (·.mtl4)

/-- The known values the `fence_update` kernels store to fence word `f`. -/
def updVals (f : Option Nat) : List Nat :=
  (t.mlx.filter fun m => m.upd && m.fence == f).filterMap (·.v)

/-- `Order._build`, MLX fast-synch fence kernels: `fence_update(F, v)` in `e1` precedes
`fence_wait(F, w)` in `e2` (same fence buffer, any queue) when `v` releases `w`, or a value is
unknown. -/
def MlxE (bv : Bool) (e1 e2 : Nat) : Prop :=
  e1 ≠ e2 ∧ ∃ m1 ∈ t.mlx, ∃ m2 ∈ t.mlx, m1.upd = true ∧ m2.upd = false ∧ m1.fence = m2.fence ∧
    m1.enc = e1 ∧ m2.enc = e2 ∧
    ∀ v ∈ m1.v.toList, ∀ w ∈ m2.v.toList, Releases bv (updVals t m2.fence) v w

/-- Queue position of command buffer `c` (0 if unknown), the first sort key of
`Order._tracked_edges`. -/
def qpos (c : Nat) : Nat := (queuedOf t c).getD 0

/-- One more than the largest operation position. -/
def bnd : Nat := t.ops.foldr (fun o m => max (o.n + 1) m) 0

/-- The order of `Order._tracked_edges`: queue position, then call order (`bnd` exceeds every
position, so this is the lexicographic order on `(qpos, n)`). -/
def tkey (o : Op) : Nat := qpos t o.cb * bnd t + o.n

/-- The queue `_tracked_edges` files `o`'s use of buffer `u` under: tracked buffer, command
buffer committed on a known queue (empty: not looked at). -/
def useQ (o : Op) (u : Nat) : List Nat :=
  match t.cb o.cb with
  | some c =>
    if u ∈ o.bufs ∧ t.untracked u = false ∧ c.mtl4 = false ∧ (t.enc o.enc).all (!·.mtl4) ∧
        c.q ≠ 0 ∧ c.commit.isSome then [c.q] else []
  | none => []

/-- An operation `_tracked_edges` looks at: it binds tracked buffer `u`, and its command buffer
is committed on known queue `q`. -/
def TUse (o : Op) (u q : Nat) : Prop := o ∈ t.ops ∧ q ∈ useQ t o u

/-- `w` is the last writer of `(q, u)` before `o` (`last_w` when `o` is processed). -/
def LastW (u q : Nat) (w o : Op) : Prop :=
  TUse t w u q ∧ mw w u = true ∧ tkey t w < tkey t o ∧
    ∀ o' ∈ t.ops, TUse t o' u q → mw o' u = true → tkey t o' < tkey t o → tkey t o' ≤ tkey t w

/-- `Order._tracked_edges`: the last writer's encoder precedes every later user; a writer is
also preceded by the readers since the last writer. -/
def TrackedE (e1 e2 : Nat) : Prop :=
  e1 ≠ e2 ∧ ∃ o ∈ t.ops, o.enc = e2 ∧ ∃ u ∈ o.bufs, ∃ q ∈ useQ t o u,
    (∃ w ∈ t.ops, LastW t mw u q w o ∧ w.enc = e1) ∨
    (mw o u = true ∧ ∃ r ∈ t.ops, TUse t r u q ∧ mw r u = false ∧ tkey t r < tkey t o ∧
      r.enc = e1 ∧ ∀ o' ∈ t.ops, TUse t o' u q → mw o' u = true → tkey t o' < tkey t o →
        tkey t o' < tkey t r)

/-- The nodes of `Order._succ`: encoders, `("ev", event, value)`, host steps (`("host", i)`,
here by position). -/
inductive Node where
  | enc (e : Nat)
  | ev (ev v : Nat)
  | step (s : Nat)
  deriving DecidableEq

/-- Encoder `e`'s command buffer was committed at `s`. -/
def CommittedAt (e s : Nat) : Prop :=
  ∃ i ∈ (t.enc e).toList, ∃ c ∈ (t.cb i.cb).toList, c.commit = some s

/-- Encoder `e` precedes a signal of `(ev, v)` (command-buffer or queue level). -/
def SigEnc (e ev v : Nat) : Prop :=
  (∃ g ∈ t.signals, g.ev = ev ∧ g.v = v ∧ EncBefore t e g.cb g.n) ∨
  (∃ g ∈ t.qSignals, g.ev = ev ∧ g.v = v ∧ EncBeforeQ t e g.q g.n)

/-- Host step `s` causes `(ev, v)` to be signalled. -/
def StepEv (s ev v : Nat) : Prop :=
  (∃ g ∈ t.signals, g.ev = ev ∧ g.v = v ∧ ∃ c ∈ (t.cb g.cb).toList, c.commit = some s) ∨
  (∃ h ∈ t.hostSig, h.n = s ∧ h.ev = ev ∧ h.v = v) ∨
  (∃ g ∈ t.qSignals, g.n = s ∧ g.ev = ev ∧ g.v = v)

/-- `Order._succ` (`bv`: the former `Order(by_value=True)`): encoder edges (Metal 3 fences,
tracked resources, MLX fence kernels); an encoder before a signal → the node of the signalled
value; a value's node → the next lower value's (`bv` only); the node of the least value `≥ w` →
the encoders after a wait for `w`; a host step → the encoders of the command buffer it commits
and the nodes of that command buffer's signals, or the node of the value it sets. Metal 4
stage/position-exact queue barriers and fences are decided by `M4Ord`. -/
def GE (bv : Bool) : Node → Node → Prop
  | .enc e1, .enc e2 => FenceE t e1 e2 ∨ TrackedE t mw e1 e2 ∨ MlxE t bv e1 e2
  | .enc e, .ev ev v => SigEnc t e ev v
  | .ev ev v, .ev ev' v' => bv = true ∧ ev' = ev ∧ v' < v ∧ v ∈ vals t ev ∧ v' ∈ vals t ev
  | .ev ev v, .enc e =>
    (∃ w ∈ t.waits, w.ev = ev ∧ least (vals t ev) w.v = some v ∧ EncAfter t e w.cb w.n) ∨
    (∃ w ∈ t.qWaits, w.ev = ev ∧ least (vals t ev) w.v = some v ∧ EncAfterQ t e w.q w.n)
  | .step s, .enc e => CommittedAt t e s
  | .step s, .ev ev v => StepEv t s ev v
  | _, _ => False

/-- Whether no other signal on event `ev` (`hostSig`, `qSignals`, or a distinct CB's `signals`)
could have raised `ev ≥ v` without being guaranteed ordered after command buffer `c` (or
submitted strictly after the host read at `hn`). -/
def hostEvSafe (c : Nat) (ci : CBInfo) (ev v hn : Nat) : Bool :=
  t.hostSig.all (fun hs =>
    !(hs.ev == ev && decide (v ≤ hs.v)) || decide (hn < hs.n)) &&
  t.qSignals.all (fun qs =>
    !(qs.ev == ev && decide (v ≤ qs.v)) || decide (hn < qs.n) ||
      (ci.q != 0 && qs.q == ci.q && ci.commit.any (· < qs.n))) &&
  t.signals.all (fun g' =>
    !(g'.ev == ev && (g'.cb != c && decide (v ≤ g'.v))) || decide (hn < g'.n) ||
      match t.cb g'.cb with
      | some c' =>
        c'.commit.any (hn < ·) ||
        (!ci.mtl4 && !c'.mtl4 && ci.q != 0 && c'.q == ci.q &&
          match ci.queued, c'.queued with
          | some k1, some k2 => decide (k1 < k2)
          | _, _ => false)
      | none => false)

/-- `done_at` (`Order._build`): the times the program saw command buffer `c` complete
(`host_wait`), or saw a shared event reach a value `c` (committed before the host read) or its
queue after `c`'s commit signalled, when no other unordered signal on that event could have
raised it to that value first (`hostEvSafe`). -/
def hostTimes (c : Nat) : List Nat :=
  ((t.cb c).bind CBInfo.host).toList ++
    (t.hostEv.filter fun h =>
      (t.signals.any fun g =>
        g.cb == c &&
        ((t.cb c).any fun ci => ci.commit.any (· < h.n) && hostEvSafe t c ci g.ev g.v h.n) &&
        g.ev == h.ev && decide (g.v ≤ h.v) && decide (g.n < h.n)) ||
      (t.qSignals.any fun g =>
        match t.cb c with
        | some ci => ci.q != 0 && ci.q == g.q && ci.commit.any (· < g.n) &&
            hostEvSafe t c ci g.ev g.v h.n &&
            g.ev == h.ev && decide (g.v ≤ h.v) && decide (g.n < h.n)
        | none => false)).map (·.n)

/-- `weak_at`: the recorder saw command buffer `c` complete. -/
def doneTimes (c : Nat) : List Nat := ((t.cb c).bind CBInfo.complete).toList

/-- Completions seen by the program or only by the recorder. -/
def laxTimes (c : Nat) : List Nat := hostTimes t c ++ doneTimes t c

/-- The host steps (`steps` in `Order._build`): commits, `setSignaledValue:` and `q_signal` calls. -/
def stepTimes : List Nat := t.cbs.filterMap (·.2.commit) ++ t.hostSig.map (·.n) ++ t.qSignals.map (·.n)

/-- Every node an edge can start or end at. -/
def nodes : List Node :=
  t.encs.map (fun p => Node.enc p.1) ++ t.fenceUpd.map (fun u => Node.enc u.enc) ++
    t.fenceWait.map (fun w => Node.enc w.enc) ++ t.ops.map (fun o => Node.enc o.enc) ++
    t.mlx.map (fun m => Node.enc m.enc) ++ t.signals.map (fun g => Node.ev g.ev g.v) ++
    t.hostSig.map (fun h => Node.ev h.ev h.v) ++ t.qSignals.map (fun g => Node.ev g.ev g.v) ++
    (stepTimes t).map Node.step

variable (R : Node → Node → Prop)

/-- The host hop of `Order.reaches` from encoder `x` to operation `b` (reachability `R`, seen
times `tm`): `x`'s command buffer is not `b`'s and was seen done before `b`'s command buffer was
committed, or before a host step that reaches `b` (`_after_step`). -/
def HopR (tm : Nat → List Nat) (x : Nat) (b : Op) : Prop :=
  ∃ ix ∈ (t.enc x).toList, ix.cb ≠ b.cb ∧ ∃ h ∈ tm ix.cb,
    (∃ c ∈ (t.cb b.cb).toList, ∃ k ∈ c.commit.toList, h < k) ∨
    ∃ s ∈ stepTimes t, h < s ∧ R (.step s) (.enc b.enc)

/-- `Order.reaches` over the graph `GE bv` with reachability `R`: a path of at least one edge
from `a`'s encoder to `b`'s, or an encoder reachable from `a`'s with a host hop to `b`. It returns
`True` for `tm = hostTimes`, `"weak"` when only `tm = laxTimes` holds. -/
def ReachR (bv : Bool) (tm : Nat → List Nat) (a b : Op) : Prop :=
  (∃ z ∈ nodes t, GE t mw bv (.enc a.enc) z ∧ R z (.enc b.enc)) ∨
  ∃ x ∈ t.encs.map Prod.fst, R (.enc a.enc) (.enc x) ∧ HopR t R tm x b

/-- The reverse check's pre-test: an encoder created no earlier than `b`'s reaches `a`'s, or a host step
after `b` does. -/
def MayReachR (b a : Op) : Prop :=
  (∃ ib ∈ (t.enc b.enc).toList, ∃ p ∈ t.encs, ib.n ≤ p.2.n ∧ R (.enc p.1) (.enc a.enc)) ∨
  ∃ s ∈ stepTimes t, b.n < s ∧ R (.step s) (.enc a.enc)

/-- A Metal 3 memory barrier of `a`'s encoder between `a` and `b` that covers resource `u`
(`Order.ordered`, `buf_barriers` / `tex_barriers` / `res_barriers`). -/
def BarrierBetween (a b : Op) (u : Nat) : Prop :=
  ∃ br ∈ t.barriers, br.enc = a.enc ∧ a.n < br.n ∧ br.n < b.n ∧ br.m4 = false ∧
    (br.coversScope t u = true ∨ u ∈ br.res)

/-- Insertion sort of barriers by ascending event position `n`. -/
def insBar (x : Barrier) : List Barrier → List Barrier
  | [] => [x]
  | y :: ys => if x.n ≤ y.n then x :: y :: ys else y :: insBar x ys

def sortBars : List Barrier → List Barrier
  | [] => []
  | x :: xs => insBar x (sortBars xs)

/-- One step of stage-mask reachability across a visibility-effective Metal 4 intra-encoder barrier. -/
def m4StageStep (init : Nat) (reached : Nat) (br : Barrier) : Nat :=
  if ((init ||| reached) &&& br.after) != 0 then reached ||| br.before else reached

/-- Visibility-effective Metal 4 intra-encoder barriers of `enc`, sorted by position `n`. -/
def m4BarsEnc (enc : Nat) : List Barrier :=
  sortBars (t.barriers.filter fun br => br.enc == enc && br.m4 && br.visOk)

/-- Stage mask reachable from `init` across one or more visibility-effective Metal 4 intra-encoder
barriers in `enc` strictly between `lo` and `hi` (in ascending position order). -/
def m4ReachStages (enc lo hi init : Nat) : Nat :=
  ((m4BarsEnc t enc).filter fun br => decide (lo < br.n) && decide (br.n < hi)).foldl
    (m4StageStep init) 0

/-- Stage-exact, visibility-aware Metal 4 intra-encoder barrier chain between `a` and `b`. -/
def M4BarrierBetween (a b : Op) : Prop :=
  (m4ReachStages t a.enc a.n b.n a.stage &&& b.stage) != 0

/-- `a` and `b` are commands of one `executeCommandsInBuffer` call of `a`'s encoder: the call's
positions include both. -/
def InCall (a b : Op) : Prop :=
  ∃ c ∈ t.calls, c.enc = a.enc ∧ c.lo ≤ a.n ∧ b.n ≤ c.hi

/-- `Order.ordered`, same encoder: blit encoders and serial compute encoders order their
commands, but not two commands of one indirect command buffer call; concurrent ones need a
Metal 3 barrier covering the buffer or a stage- and visibility-effective Metal 4 barrier chain. -/
def IntraOrdered (a b : Op) (u : Nat) : Prop :=
  ∀ i ∈ (t.enc a.enc).toList, i.compute = false ∨ (i.concurrent = false ∧ ¬ InCall t a b) ∨
    BarrierBetween t a b u ∨ M4BarrierBetween t a b

/-- `Order.ordered`: a tracked buffer orders Metal 3 operations of different encoders unless
`Order.relation` is "cross-queue" (one command buffer, or one known queue). Metal 4 has no
automatic hazard tracking. -/
def Shortcut (a b : Op) (u : Nat) : Prop :=
  t.untracked u = false ∧ isMtl4 t a = false ∧ isMtl4 t b = false ∧
    (a.cb = b.cb ∨ ∃ ca ∈ (t.cb a.cb).toList, ∃ cb ∈ (t.cb b.cb).toList, ca.q ≠ 0 ∧ ca.q = cb.q)

/-- Whether the trace carries any Metal 4 cross-encoder synchronisation (`q_barrier` or
stage-annotated Metal 4 fence); `false` on all Metal 3 traces (O(1) fast path). -/
def hasM4Cross : Bool :=
  !t.qBarriers.isEmpty || t.fenceUpd.any (·.stages.isSome) || t.fenceWait.any (·.stages.isSome)

/-- A Metal 4 fence update/wait match (at least one side carries Metal 4 `stages`, on the same
or unknown command queue). -/
def m4FencePair (u w : FenceEv) : Bool :=
  (u.stages.isSome || w.stages.isSome) && u.enc != w.enc && sameQueueEnc t u.enc w.enc &&
    u.fence == w.fence && fenceOrder t u w

/-- Inside one encoder, stage mask `st1` at `n1` reaches `st2` at `n2` (`n1 < n2`) either by
direct stage overlap or through visibility-effective Metal 4 intra-encoder barriers. -/
def m4StageBridge (enc n1 st1 n2 st2 : Nat) : Bool :=
  decide (n1 < n2) && (((st1 ||| m4ReachStages t enc n1 n2 st1) &&& st2) != 0)

def m4FenceStep (cur : List FenceEv) : List FenceEv :=
  let next := t.fenceUpd.filter fun u2 =>
    u2.stages.isSome && !cur.contains u2 &&
    cur.any fun u1 => t.fenceWait.any fun w1 =>
      m4FencePair t u1 w1 && w1.enc == u2.enc &&
      m4StageBridge t w1.enc w1.n (w1.stages.getD stageCompute) u2.n (u2.stages.getD stageCompute)
  if next.isEmpty then cur else cur ++ next

def m4FenceClosureGo : Nat → List FenceEv → List FenceEv
  | 0, cur => cur
  | k + 1, cur =>
    let cur' := m4FenceStep t cur
    if cur'.length == cur.length then cur else m4FenceClosureGo k cur'

/-- All Metal 4 fence updates reachable from operation `a` by 0 or more Metal 4 fence hops. -/
def m4FenceReach (a : Op) : List FenceEv :=
  let init := t.fenceUpd.filter fun u => u.enc == a.enc && u.coversUpd a &&
    (u.stages.isSome || t.fenceWait.any fun w => w.fence == u.fence && w.stages.isSome)
  m4FenceClosureGo t t.fenceUpd.length init

/-- Stage-exact, position-exact, visibility-aware direct Metal 4 ordering from `a` to `b`
(`a.enc ≠ b.enc`): consumer `q_barrier` in `b.enc` (`qb.n < b.n`), producer `q_barrier` in
`a.enc` (`a.n < qb.n`) or an intermediate encoder (`PriorEnc` on both sides), Metal 4 fence
chains (`u.coversUpd a` -> `w.coversWait b`), or a Metal 4 fence chain bridged to a producer
`q_barrier`. -/
def m4Direct (a b : Op) : Bool :=
  a.enc != b.enc && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.after &&& a.stage) != 0 && (qb.before &&& b.stage) != 0 &&
      if !qb.isProducer then
        qb.enc == b.enc && decide (qb.n < b.n) && decide (PriorEnc t a.enc b.enc)
      else
        (qb.enc == a.enc && decide (a.n < qb.n) && decide (PriorEnc t a.enc b.enc)) ||
        (decide (PriorEnc t a.enc qb.enc) && decide (PriorEnc t qb.enc b.enc))) ||
    (m4FenceReach t a).any (fun u => t.fenceWait.any fun w =>
      m4FencePair t u w && (
        (w.enc == b.enc && w.coversWait b) ||
        (decide (PriorEnc t w.enc b.enc) && t.qBarriers.any fun qb =>
          qb.visOk && qb.isProducer && qb.enc == w.enc &&
          m4StageBridge t w.enc w.n (w.stages.getD stageCompute) qb.n qb.after &&
          (qb.before &&& b.stage) != 0))))

/-- Compute, blit, and ML stages that can carry GPU operations in our trace model. -/
def stageAllOps : Nat := stageCompute ||| stageML

/-- Whether stage mask `st` at position `pos` (or encoder start when `pos = none`) in `em`
orders before operation `o` in `em` (directly or through intra-encoder Metal 4 barriers). -/
def m4CoversOpOut (em : Nat) (pos : Option Nat) (st : Nat) (o : Op) : Bool :=
  match pos with
  | some p => m4StageBridge t em p st o.n o.stage
  | none =>
    ((st ||| ((m4BarsEnc t em).filter fun br => decide (br.n < o.n)).foldl (m4StageStep st) 0) &&&
      o.stage) != 0

/-- Whether stage mask `st` at position `pos` (or encoder start when `pos = none`) in `em`
covers every operation, Metal 3 fence update, and MLX fence op in `em` (for chaining into
encoder-wide `GE` edges out of `em`). -/
def m4CoversEncOut (em : Nat) (pos : Option Nat) (st : Nat) : Bool :=
  let emOps := t.ops.filter (·.enc == em)
  let emUpds := t.fenceUpd.filter fun u => u.enc == em && u.stages.isNone
  let emMlx := t.mlx.filter (·.enc == em)
  let opsOk :=
    if emOps.isEmpty then (st &&& stageAllOps) != 0
    else emOps.all (m4CoversOpOut t em pos st)
  let updsOk := match pos with
    | some p => emUpds.all fun u => decide (p < u.n)
    | none => true
  let mlxOk := emMlx.all fun m =>
    match pos, m.n with
    | some p, some mn => m4StageBridge t em p st mn stageDispatch
    | some _, none => false
    | none, some mn =>
      ((st ||| ((m4BarsEnc t em).filter fun br => decide (br.n < mn)).foldl
        (m4StageStep st) 0) &&& stageDispatch) != 0
    | none, none => (st &&& stageDispatch) != 0
  opsOk && updsOk && mlxOk

/-- Whether stage mask `st` at position `pos` (or encoder start when `pos = none`) in `em`
stalls at least one operation in `em` (or covers a compute/blit/ML stage when `em` has no ops),
sufficient for `em`'s command buffer completion (`HopR`). -/
def m4CoversEncHop (em : Nat) (pos : Option Nat) (st : Nat) : Bool :=
  let emOps := t.ops.filter (·.enc == em)
  if emOps.isEmpty then (st &&& stageAllOps) != 0
  else emOps.any (m4CoversOpOut t em pos st)

/-- Whether stage mask `st` at position `pos` (or encoder end when `pos = none`) in `em`
covers every operation, Metal 3 fence wait, and MLX fence op in `em` (for chaining after
encoder-wide `GE` edges into `em`). -/
def m4CoversEncIn (em : Nat) (pos : Option Nat) (st : Nat) : Bool :=
  let emOps := t.ops.filter (·.enc == em)
  let emWaits := t.fenceWait.filter fun w => w.enc == em && w.stages.isNone
  let emMlx := t.mlx.filter (·.enc == em)
  let opsOk :=
    if emOps.isEmpty then (st &&& stageAllOps) != 0
    else emOps.all fun o =>
      match pos with
      | some p => m4StageBridge t em o.n o.stage p st
      | none =>
        ((o.stage ||| ((m4BarsEnc t em).filter fun br => decide (o.n < br.n)).foldl
          (m4StageStep o.stage) 0) &&& st) != 0
  let waitsOk := match pos with
    | some p => emWaits.all fun w => decide (w.n < p)
    | none => true
  let mlxOk := emMlx.all fun m =>
    match pos, m.n with
    | some p, some mn => m4StageBridge t em mn stageDispatch p st
    | some _, none => false
    | none, some mn =>
      ((stageDispatch ||| ((m4BarsEnc t em).filter fun br => decide (mn < br.n)).foldl
        (m4StageStep stageDispatch) 0) &&& st) != 0
    | none, none => (st &&& stageDispatch) != 0
  opsOk && waitsOk && mlxOk

/-- Operation `a` is ordered before encoder `em` (`a.enc ≠ em`) by a stage/position/visibility-exact
Metal 4 queue barrier or fence chain covering all work/outgoing edges of `em` (for chaining into
encoder-wide `GE` reachability). -/
def m4Out (a : Op) (em : Nat) : Bool :=
  a.enc != em && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.after &&& a.stage) != 0 &&
      if !qb.isProducer then
        qb.enc == em && decide (PriorEnc t a.enc em) && m4CoversEncOut t em (some qb.n) qb.before
      else
        ((qb.enc == a.enc && decide (a.n < qb.n) && decide (PriorEnc t a.enc em)) ||
         (decide (PriorEnc t a.enc qb.enc) && decide (PriorEnc t qb.enc em))) &&
        m4CoversEncOut t em none qb.before) ||
    (m4FenceReach t a).any (fun u => t.fenceWait.any fun w =>
      w.enc == em && m4FencePair t u w &&
      match w.stages with
      | none => true
      | some ws => m4CoversEncOut t em (some w.n) ws))

/-- Operation `a` is ordered before `em`'s completion (`a.enc ≠ em`) by a stage/position/visibility-exact
Metal 4 queue barrier or fence chain stalling at least one operation in `em` (for chaining into
command-buffer completion `HopR`). -/
def m4OutHop (a : Op) (em : Nat) : Bool :=
  a.enc != em && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.after &&& a.stage) != 0 &&
      if !qb.isProducer then
        qb.enc == em && decide (PriorEnc t a.enc em) && m4CoversEncHop t em (some qb.n) qb.before
      else
        ((qb.enc == a.enc && decide (a.n < qb.n) && decide (PriorEnc t a.enc em)) ||
         (decide (PriorEnc t a.enc qb.enc) && decide (PriorEnc t qb.enc em))) &&
        m4CoversEncHop t em none qb.before) ||
    (m4FenceReach t a).any (fun u => t.fenceWait.any fun w =>
      w.enc == em && m4FencePair t u w &&
      match w.stages with
      | none => true
      | some ws => m4CoversEncHop t em (some w.n) ws))

/-- Encoder `em` is ordered before operation `b` (`em ≠ b.enc`) by a stage/position/visibility-exact
Metal 4 queue barrier or fence covering all work/incoming edges of `em` (for chaining after
encoder-wide `GE` reachability). -/
def m4In (em : Nat) (b : Op) : Bool :=
  em != b.enc && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.before &&& b.stage) != 0 &&
      if !qb.isProducer then
        qb.enc == b.enc && decide (qb.n < b.n) && decide (PriorEnc t em b.enc) &&
          m4CoversEncIn t em none qb.after
      else
        (qb.enc == em && decide (PriorEnc t em b.enc) && m4CoversEncIn t em (some qb.n) qb.after) ||
        (decide (PriorEnc t em qb.enc) && decide (PriorEnc t qb.enc b.enc) &&
          m4CoversEncIn t em none qb.after)) ||
    t.fenceUpd.any (fun u => u.enc == em &&
      (match u.stages with
       | none => true
       | some us => m4CoversEncIn t em (some u.n) us) &&
      t.fenceWait.any fun w => w.enc == b.enc && m4FencePair t u w && w.coversWait b))

/-- Metal 4 cross-encoder ordering from `a` to `b`, combining `m4Direct` with `m4Out` → `GE`
reachability, `m4OutHop` → CB completion (`HopR`), and `GE` reachability → `m4In`. -/
def M4Ord (R : Node → Node → Prop) (bv : Bool) (tm : Nat → List Nat) (a b : Op) : Prop :=
  hasM4Cross t = true ∧ a.enc ≠ b.enc ∧ (
    m4Direct t a b = true ∨
    (∃ em ∈ t.encs.map Prod.fst, em ≠ b.enc ∧
      ((m4Out t a em = true ∧ R (.enc em) (.enc b.enc)) ∨
       (m4OutHop t a em = true ∧ HopR t R tm em b))) ∨
    (∃ em ∈ t.encs.map Prod.fst, em ≠ a.enc ∧
      (∃ z ∈ nodes t, GE t mw bv (.enc a.enc) z ∧ R z (.enc em)) ∧
      m4In t em b = true))

end Checker

/-! ## Decidability -/

section Dec
variable (t : Trace) (mw : Op → Nat → Bool)

instance decFenceE (e1 e2 : Nat) : Decidable (FenceE t e1 e2) := by unfold FenceE; infer_instance
instance decReleases (bv : Bool) (l : List Nat) (v w : Nat) : Decidable (Releases bv l v w) := by
  unfold Releases; infer_instance
instance decEncBefore (e c n : Nat) : Decidable (EncBefore t e c n) := by
  unfold EncBefore; infer_instance
instance decEncAfter (e c n : Nat) : Decidable (EncAfter t e c n) := by
  unfold EncAfter; infer_instance
instance decEncBeforeQ (e q n : Nat) : Decidable (EncBeforeQ t e q n) := by
  unfold EncBeforeQ; infer_instance
instance decEncAfterQ (e q n : Nat) : Decidable (EncAfterQ t e q n) := by
  unfold EncAfterQ; infer_instance
instance decSigEnc (e ev v : Nat) : Decidable (SigEnc t e ev v) := by
  unfold SigEnc; infer_instance
instance decStepEv (s ev v : Nat) : Decidable (StepEv t s ev v) := by
  unfold StepEv; infer_instance
instance decMlxE (bv : Bool) (e1 e2 : Nat) : Decidable (MlxE t bv e1 e2) := by
  unfold MlxE; infer_instance
instance decTUse (o : Op) (u q : Nat) : Decidable (TUse t o u q) := by unfold TUse; infer_instance
instance decLastW (u q : Nat) (w o : Op) : Decidable (LastW t mw u q w o) := by
  unfold LastW; infer_instance
instance decTrackedE (e1 e2 : Nat) : Decidable (TrackedE t mw e1 e2) := by
  unfold TrackedE; infer_instance
instance decCommittedAt (e s : Nat) : Decidable (CommittedAt t e s) := by
  unfold CommittedAt; infer_instance

instance decGE (bv : Bool) : DecidableRel (GE t mw bv) := fun x y => by
  cases x <;> cases y <;> unfold GE <;> infer_instance

variable (R : Node → Node → Prop) [DecidableRel R]

instance decHopR (tm : Nat → List Nat) (x : Nat) (b : Op) : Decidable (HopR t R tm x b) := by
  unfold HopR; infer_instance
instance decReachR (bv : Bool) (tm : Nat → List Nat) (a b : Op) :
    Decidable (ReachR t mw R bv tm a b) := by
  unfold ReachR; infer_instance
instance decMayReachR (b a : Op) : Decidable (MayReachR t R b a) := by
  unfold MayReachR; infer_instance
instance decInCall (a b : Op) : Decidable (InCall t a b) := by unfold InCall; infer_instance
instance decM4BarrierBetween (a b : Op) : Decidable (M4BarrierBetween t a b) := by
  unfold M4BarrierBetween; infer_instance
instance decIntraOrdered (a b : Op) (u : Nat) : Decidable (IntraOrdered t a b u) := by
  unfold IntraOrdered BarrierBetween M4BarrierBetween InCall; infer_instance
instance decShortcut (a b : Op) (u : Nat) : Decidable (Shortcut t a b u) := by
  unfold Shortcut; infer_instance
instance decM4Ord (bv : Bool) (tm : Nat → List Nat) (a b : Op) :
    Decidable (M4Ord t mw R bv tm a b) := by
  unfold M4Ord; infer_instance

end Dec

/-! ## The verdict on a pair -/

/-- No pair; a "-serialized" pair (SUSPECT); an unordered pair (may become DEFINITE). -/
inductive Verdict where
  | ordered | serialized | unordered
  deriving DecidableEq, Repr

section Verdict
variable (t : Trace) (mw : Op → Nat → Bool) (Rt Rf : Node → Node → Prop)

/-- `Order.ordered(a, b, u)` says "ordered" (`Rt`: reachability in the forward graph). -/
def FwdOrd (a b : Op) (u : Nat) : Prop :=
  (a.enc = b.enc ∧ IntraOrdered t a b u) ∨
  (a.enc ≠ b.enc ∧ (Shortcut t a b u ∨ ReachR t mw Rt true (hostTimes t) a b ∨
    M4Ord t mw Rt true (hostTimes t) a b))

/-- `Order.ordered(a, b, u)` says "-serialized" (when it does not say "ordered"). -/
def FwdWeak (a b : Op) (u : Nat) : Prop :=
  a.enc ≠ b.enc ∧ ¬ Shortcut t a b u ∧ (ReachR t mw Rt true (laxTimes t) a b ∨
    M4Ord t mw Rt true (laxTimes t) a b)

/-- The reverse check of the former `unordered_pair` says `True` (`Rf`: reachability in the
graph of the former `Order(by_value=False)`). -/
def RevOrd (a b : Op) : Prop :=
  (MayReachR t Rf b a ∧ ReachR t mw Rf false (hostTimes t) b a) ∨
  M4Ord t mw Rf false (hostTimes t) b a

/-- The reverse check says `"weak"` (when it does not say `True`). -/
def RevWeak (a b : Op) : Prop :=
  (MayReachR t Rf b a ∧ ReachR t mw Rf false (laxTimes t) b a) ∨
  M4Ord t mw Rf false (laxTimes t) b a

instance decFwdOrd [DecidableRel Rt] (a b : Op) (u : Nat) : Decidable (FwdOrd t mw Rt a b u) := by
  unfold FwdOrd; infer_instance
instance decFwdWeak [DecidableRel Rt] (a b : Op) (u : Nat) : Decidable (FwdWeak t mw Rt a b u) := by
  unfold FwdWeak; infer_instance
instance decRevOrd [DecidableRel Rf] (a b : Op) : Decidable (RevOrd t mw Rf a b) := by
  unfold RevOrd; infer_instance
instance decRevWeak [DecidableRel Rf] (a b : Op) : Decidable (RevWeak t mw Rf a b) := by
  unfold RevWeak; infer_instance

/-- The former `unordered_pair(order, rev, a, b, u)` for `a` encoded before `b`, given
reachabilities. -/
def verdictR [DecidableRel Rt] [DecidableRel Rf] (a b : Op) (u : Nat) : Verdict :=
  if FwdOrd t mw Rt a b u ∨ RevOrd t mw Rf a b then .ordered
  else if FwdWeak t mw Rt a b u ∨ RevWeak t mw Rf a b then .serialized
  else .unordered

open Classical in
/-- The checker's verdict on the pair `a`, `b` (`a` encoded first) on buffer `u`: `verdictR`
with the reachability of the two graphs. -/
noncomputable def verdict (a b : Op) (u : Nat) : Verdict :=
  verdictR t mw (Star (GE t mw true)) (Star (GE t mw false)) a b u

end Verdict

/-! ## What the program can rely on -/

section Spec
variable (t : Trace) (mwR : Op → Nat → Bool)

/-- Value `v` on `ev` releases a wait (command-buffer or queue level) before encoder `e`. -/
def WaitEnc (bv : Bool) (ev v e : Nat) : Prop :=
  (∃ w ∈ t.waits, w.ev = ev ∧ Releases bv (vals t ev) v w.v ∧ EncAfter t e w.cb w.n) ∨
  (∃ w ∈ t.qWaits, w.ev = ev ∧ Releases bv (vals t ev) v w.v ∧ EncAfterQ t e w.q w.n)

/-- Signal releases wait (the same event): encoders before the signal precede encoders after the wait. -/
def EventE (bv : Bool) (e1 e2 : Nat) : Prop :=
  ∃ ev v, SigEnc t e1 ev v ∧ WaitEnc t bv ev v e2

/-- Hazard tracking: passes `o1` before `o2` in one queue (queue order), both bind tracked
buffer `u`, one of them at an argument that may be written (`mwR`). -/
def TPair (u q : Nat) (o1 o2 : Op) : Prop :=
  TUse t o1 u q ∧ TUse t o2 u q ∧ o1.enc ≠ o2.enc ∧ tkey t o1 < tkey t o2 ∧
    (mwR o1 u = true ∨ mwR o2 u = true)

def SpecTracked (e1 e2 : Nat) : Prop :=
  ∃ u q o1 o2, TPair t mwR u q o1 o2 ∧ o1.enc = e1 ∧ o2.enc = e2

/-- Encoder-to-encoder edges carried out by the GPU. -/
def SpecGpu (bv : Bool) (e1 e2 : Nat) : Prop :=
  FenceE t e1 e2 ∨ EventE t bv e1 e2 ∨ MlxE t bv e1 e2 ∨ SpecTracked t mwR e1 e2

/-- Host step `s` starts encoder `e`: it commits `e`'s command buffer, or sets / commits / queues a
signal that releases a wait before `e`. -/
def StepTo (bv : Bool) (s e : Nat) : Prop :=
  CommittedAt t e s ∨ ∃ ev v, StepEv t s ev v ∧ WaitEnc t bv ev v e

/-- Host synchronisation: `e1`'s command buffer was seen done (times `tm`), then a host step
started `e2`. -/
def HostE (tm : Nat → List Nat) (bv : Bool) (e1 e2 : Nat) : Prop :=
  ∃ i1 ∈ (t.enc e1).toList, ∃ h ∈ tm i1.cb, ∃ s ∈ stepTimes t, h < s ∧ StepTo t bv s e2

/-- Spec edges between encoders. -/
inductive SpecE (tm : Nat → List Nat) (bv : Bool) : Nat → Nat → Prop
  | gpu {e1 e2 : Nat} : SpecGpu t mwR bv e1 e2 → SpecE tm bv e1 e2
  | host {e1 e2 : Nat} : HostE t tm bv e1 e2 → SpecE tm bv e1 e2

/-- Ordering inside one encoder, for buffer `u`. -/
inductive IntraE (u : Nat) : Op → Op → Prop
  | blit {a b : Op} {i : EncInfo} : a.enc = b.enc → t.enc a.enc = some i → i.compute = false →
      a.n < b.n → IntraE u a b
  | serial {a b : Op} {i : EncInfo} : a.enc = b.enc → t.enc a.enc = some i →
      i.concurrent = false → a.n < b.n → ¬ InCall t a b → IntraE u a b
  | barrier {a b : Op} {br : Barrier} : a.enc = b.enc → br ∈ t.barriers → br.enc = a.enc →
      a.n < br.n → br.n < b.n → br.m4 = false → (br.coversScope t u = true ∨ u ∈ br.res) → IntraE u a b
  | m4barrier {a b : Op} {br : Barrier} : a.enc = b.enc → br ∈ t.barriers → br.enc = a.enc →
      a.n < br.n → br.n < b.n → br.m4 = true → br.visOk = true →
      (br.after &&& a.stage) != 0 → (br.before &&& b.stage) != 0 →
      (∃ k, a.stage = 1 <<< k) → (∃ k, b.stage = 1 <<< k) → IntraE u a b

/-- Operation-level edges for buffer `u`: inside an encoder, or between different encoders. -/
inductive OpE (tm : Nat → List Nat) (bv : Bool) (u : Nat) : Op → Op → Prop
  | intra {a b : Op} : IntraE t u a b → OpE tm bv u a b
  | cross {a b : Op} : a.enc ≠ b.enc → Plus (SpecE t mwR tm bv) a.enc b.enc → OpE tm bv u a b

end Spec

/-! ## Hypotheses on the trace -/

section Hyp
variable (t : Trace) (mw mwR : Op → Nat → Bool)

/-- Every operation's command buffer is its encoder's (the recorder writes both). -/
def OpWf : Prop := ∀ o ∈ t.ops, ∃ i ∈ (t.enc o.enc).toList, i.cb = o.cb

/-- Event positions are distinct. -/
def DistinctN : Prop := ∀ o ∈ t.ops, ∀ o' ∈ t.ops, o.n = o'.n → o = o'

/-- Causality: a command buffer is seen done (times `tm`) only after every host step that leads
to it through the checker's exact edges. -/
def Causal (tm : Nat → List Nat) : Prop :=
  ∀ s y, Star (GE t mw false) (.step s) (.enc y) → ∀ iy ∈ (t.enc y).toList, ∀ h ∈ tm iy.cb, s < h

/-- Operation `o` is encoded before its command buffer is committed. -/
def CommittedAfter (o : Op) : Prop := ∃ c ∈ (t.cb o.cb).toList, ∃ k ∈ c.commit.toList, o.n < k

/-- No chain of spec edges returns to its start (such a chain is a GPU deadlock). -/
def Acyclic (tm : Nat → List Nat) : Prop := ∀ e, ¬ Plus (SpecE t mwR tm false) e e

/-- Whether recorded event signals are monotonic: no host `setSignaledValue:` lowers an event
below an earlier host or GPU signal, no later GPU signal lowers an event below an earlier host
signal, and no two GPU signals (`signals` or `qSignals`, including cross-queue or unknown queue)
decrease an event's value. -/
def eventsMonotonicB : Bool :=
  let hostOk := t.hostSig.all fun h2 =>
    t.hostSig.all (fun h1 => !(h1.ev == h2.ev && h1.n < h2.n) || decide (h1.v ≤ h2.v)) &&
    t.signals.all (fun g => !(g.ev == h2.ev && g.n < h2.n) || decide (g.v ≤ h2.v)) &&
    t.qSignals.all (fun g => !(g.ev == h2.ev && g.n < h2.n) || decide (g.v ≤ h2.v))
  let afterHostOk := t.hostSig.all fun h1 =>
    t.signals.all (fun g =>
      !(h1.ev == g.ev && (h1.n < g.n || ((t.cb g.cb).any fun c => c.commit.any (h1.n < ·)))) ||
        decide (h1.v ≤ g.v)) &&
    t.qSignals.all (fun g => !(h1.ev == g.ev && h1.n < g.n) || decide (h1.v ≤ g.v))
  let qSigOk := t.qSignals.all fun g2 =>
    t.qSignals.all fun g1 =>
      !(g1.ev == g2.ev && g1.n < g2.n) || decide (g1.v ≤ g2.v)
  let cbSigOk := t.signals.all fun g2 =>
    t.signals.all fun g1 =>
      if g1.ev != g2.ev then true
      else if g1.cb == g2.cb then !(g1.n < g2.n) || decide (g1.v ≤ g2.v)
      else match t.cb g1.cb, t.cb g2.cb with
        | some c1, some c2 =>
          if c1.q != 0 && c1.q == c2.q then
            match c1.queued, c2.queued with
            | some k1, some k2 => !(k1 < k2) || decide (g1.v ≤ g2.v)
            | _, _ => !(g1.n < g2.n) || decide (g1.v ≤ g2.v)
          else !(g1.n < g2.n) || decide (g1.v ≤ g2.v)
        | _, _ => !(g1.n < g2.n) || decide (g1.v ≤ g2.v)
  let crossSigOk := t.signals.all fun g1 =>
    t.qSignals.all fun g2 =>
      if g1.ev != g2.ev then true
      else match t.cb g1.cb with
        | some c1 =>
          if c1.q != 0 && c1.q == g2.q then
            match c1.commit with
            | some k1 =>
              (!(k1 < g2.n) || decide (g1.v ≤ g2.v)) && (!(g2.n < k1) || decide (g2.v ≤ g1.v))
            | none =>
              (!(g1.n < g2.n) || decide (g1.v ≤ g2.v)) && (!(g2.n < g1.n) || decide (g2.v ≤ g1.v))
          else
            (!(g1.n < g2.n) || decide (g1.v ≤ g2.v)) && (!(g2.n < g1.n) || decide (g2.v ≤ g1.v))
        | none =>
          (!(g1.n < g2.n) || decide (g1.v ≤ g2.v)) && (!(g2.n < g1.n) || decide (g2.v ≤ g1.v))
  hostOk && afterHostOk && qSigOk && cbSigOk && crossSigOk

theorem eventsMonotonicB_host {h1 h2 : HostEv} (hm : eventsMonotonicB t = true)
    (h1m : h1 ∈ t.hostSig) (h2m : h2 ∈ t.hostSig) (hev : h1.ev = h2.ev) (hlt : h1.n < h2.n) :
    h1.v ≤ h2.v := by
  unfold eventsMonotonicB at hm
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, decide_eq_true_eq] at hm
  have h := ((hm.1.1.1.1 h2 h2m).1.1 h1 h1m)
  rcases h with (hne | hnl) | hle
  · exact absurd hev hne
  · exact absurd hlt hnl
  · exact hle

end Hyp

/-! ## Tracked resources: the last-writer chain covers every pair -/

/-- An element of a list maximising `f` among those satisfying `P`. -/
theorem exists_max {β : Type} (f : β → Nat) (P : β → Prop) :
    ∀ (l : List β), (∃ x ∈ l, P x) → ∃ m ∈ l, P m ∧ ∀ y ∈ l, P y → f y ≤ f m
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, ⟨x, hx, hPx⟩ => by
    rcases Classical.em (∃ x ∈ l, P x) with hl | hl
    · obtain ⟨m, hm, hPm, hmax⟩ := exists_max f P l hl
      rcases Classical.em (P a ∧ f m < f a) with ha | ha
      · refine ⟨a, List.mem_cons_self, ha.1, fun y hy hPy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hmax y hy hPy) ha.2)
      · refine ⟨m, List.mem_cons_of_mem _ hm, hPm, fun y hy hPy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_of_not_lt (fun h => ha ⟨hPy, h⟩)
        · exact hmax y hy hPy
    · have hPa : P a := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hPx
        · exact absurd ⟨x, hx, hPx⟩ hl
      refine ⟨a, List.mem_cons_self, hPa, fun y hy hPy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact absurd ⟨y, hy, hPy⟩ hl

section Tracked
variable (t : Trace) (mw : Op → Nat → Bool)

theorem n_lt_bnd : ∀ {l : List Op} {o : Op}, o ∈ l →
    o.n < l.foldr (fun o m => max (o.n + 1) m) 0
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, o, h => by
    simp only [List.foldr]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (n_lt_bnd h) (Nat.le_max_right _ _)

/-- Distinct positions give distinct `tkey`s. -/
theorem tkey_inj (hn : DistinctN t) {o o' : Op} (ho : o ∈ t.ops) (ho' : o' ∈ t.ops)
    (h : tkey t o = tkey t o') : o = o' := by
  apply hn o ho o' ho'
  have h1 : tkey t o % bnd t = o.n := by
    unfold tkey; rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (n_lt_bnd ho)
  have h2 : tkey t o' % bnd t = o'.n := by
    unfold tkey; rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (n_lt_bnd ho')
  rw [← h1, ← h2, h]

theorem mem_bufs_of_useQ {o : Op} {u q : Nat} (h : q ∈ useQ t o u) : u ∈ o.bufs := by
  unfold useQ at h
  split at h
  · split at h
    · rename_i hc; exact hc.1
    · exact absurd h List.not_mem_nil
  · exact absurd h List.not_mem_nil

theorem lastW_exists {u q : Nat} {o1 o2 : Op} (h1 : TUse t o1 u q) (hw : mw o1 u = true)
    (hlt : tkey t o1 < tkey t o2) : ∃ w, LastW t mw u q w o2 ∧ tkey t o1 ≤ tkey t w := by
  obtain ⟨m, _, ⟨hmU, hmW, hmLt⟩, hmax⟩ :=
    exists_max (tkey t) (fun w => TUse t w u q ∧ mw w u = true ∧ tkey t w < tkey t o2) t.ops
      ⟨o1, h1.1, h1, hw, hlt⟩
  exact ⟨m, ⟨hmU, hmW, hmLt, fun o' h' hu' hw' hl' => hmax o' h' ⟨hu', hw', hl'⟩⟩,
    hmax o1 h1.1 ⟨h1, hw, hlt⟩⟩

theorem trackedE_of {e1 e2 : Nat} {o : Op} {u q : Nat} (hne : e1 ≠ e2) (ho : TUse t o u q)
    (he : o.enc = e2)
    (h : (∃ w ∈ t.ops, LastW t mw u q w o ∧ w.enc = e1) ∨
      (mw o u = true ∧ ∃ r ∈ t.ops, TUse t r u q ∧ mw r u = false ∧ tkey t r < tkey t o ∧
        r.enc = e1 ∧ ∀ o' ∈ t.ops, TUse t o' u q → mw o' u = true → tkey t o' < tkey t o →
          tkey t o' < tkey t r)) :
    TrackedE t mw e1 e2 :=
  ⟨hne, o, ho.1, he, u, mem_bufs_of_useQ t ho.2, q, ho.2, h⟩

theorem star_tracked_of {e1 e2 : Nat} (h : e1 ≠ e2 → TrackedE t mw e1 e2) :
    Star (TrackedE t mw) e1 e2 := by
  rcases Classical.em (e1 = e2) with rfl | hne
  · exact Star.refl _
  · exact Star.single (h hne)

/-- **The checker's tracked-resource edges are complete.** Every pair of operations that
Metal's hazard tracking orders (same queue, same tracked buffer, one may write, in queue order)
is connected by a chain of `_tracked_edges` edges. -/
theorem tracked_closure (hn : DistinctN t) {u q : Nat} :
    ∀ (k : Nat) (o1 o2 : Op), tkey t o2 < k → TPair t mw u q o1 o2 →
      Star (TrackedE t mw) o1.enc o2.enc := by
  intro k
  induction k with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro o1 o2 hk ⟨h1, h2, _, hlt, hw⟩
    -- an edge from the last writer `w` before `o2`, if `o1` reaches `w`
    have via_w : ∀ w, LastW t mw u q w o2 → Star (TrackedE t mw) o1.enc w.enc →
        Star (TrackedE t mw) o1.enc o2.enc := fun w hW hs =>
      Star.trans hs (star_tracked_of t mw fun hne =>
        trackedE_of t mw hne h2 rfl (Or.inl ⟨w, hW.1.1, hW, rfl⟩))
    -- `o1` reaches a later operation `w` of the same queue and buffer that writes
    have to_w : ∀ w, TUse t w u q → mw w u = true → tkey t o1 ≤ tkey t w →
        tkey t w < tkey t o2 → Star (TrackedE t mw) o1.enc w.enc := fun w hU hW hle hwo => by
      rcases Nat.lt_or_eq_of_le hle with hlt' | heq
      · rcases Classical.em (o1.enc = w.enc) with he | he
        · rw [he]; exact Star.refl _
        · exact ih o1 w (by omega) ⟨h1, hU, he, hlt', Or.inr hW⟩
      · rw [tkey_inj t hn h1.1 hU.1 heq]; exact Star.refl _
    rcases Bool.eq_false_or_eq_true (mw o1 u) with hw1 | hw1
    · obtain ⟨w, hW, hle⟩ := lastW_exists t mw h1 hw1 hlt
      exact via_w w hW (to_w w hW.1 hW.2.1 hle hW.2.2.1)
    · have hw2 : mw o2 u = true := by
        rcases hw with h | h
        · rw [hw1] at h; cases h
        · exact h
      rcases Classical.em (∃ w, TUse t w u q ∧ mw w u = true ∧ tkey t o1 < tkey t w ∧
          tkey t w < tkey t o2) with ⟨w', hU', hW', h1w', hw2'⟩ | hnone
      · obtain ⟨w, hW, hle⟩ := lastW_exists t mw hU' hW' hw2'
        exact via_w w hW (to_w w hW.1 hW.2.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le h1w' hle))
          hW.2.2.1)
      · apply star_tracked_of t mw
        intro hne
        refine trackedE_of t mw hne h2 rfl (Or.inr ⟨hw2, o1, h1.1, h1, hw1, hlt, rfl, ?_⟩)
        intro o' ho' hU hW hl
        rcases Nat.lt_trichotomy (tkey t o') (tkey t o1) with h | h | h
        · exact h
        · rw [tkey_inj t hn ho' h1.1 h, hw1] at hW; cases hW
        · exact absurd ⟨o', hU, hW, h, hl⟩ hnone

end Tracked

/-! ## Completeness of the checker -/

section Complete
variable (t : Trace) (mw mwR : Op → Nat → Bool) (tm : Nat → List Nat)

theorem enc_mem_keys {e : Nat} {i : EncInfo} (h : i ∈ (t.enc e).toList) :
    e ∈ t.encs.map Prod.fst :=
  List.mem_map.mpr ⟨(e, i), lookup_mem t.encs e i (Option.mem_toList.mp h), rfl⟩

theorem mem_vals {ev v : Nat} (h : v ∈ vals t ev) :
    (∃ g ∈ t.signals, g.ev = ev ∧ g.v = v) ∨ (∃ h ∈ t.hostSig, h.ev = ev ∧ h.v = v) ∨
    (∃ g ∈ t.qSignals, g.ev = ev ∧ g.v = v) := by
  unfold vals at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      obtain ⟨hg, he⟩ := List.mem_filter.mp hg
      exact Or.inl ⟨g, hg, by simpa using he, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      obtain ⟨hg, he⟩ := List.mem_filter.mp hg
      exact Or.inr (Or.inl ⟨g, hg, by simpa using he, rfl⟩)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    obtain ⟨hg, he⟩ := List.mem_filter.mp hg
    exact Or.inr (Or.inr ⟨g, hg, by simpa using he, rfl⟩)

theorem signal_mem_vals {g : EvCmd} (h : g ∈ t.signals) : g.v ∈ vals t g.ev := by
  unfold vals
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩))

theorem hostSig_mem_vals {g : HostEv} (h : g ∈ t.hostSig) : g.v ∈ vals t g.ev := by
  unfold vals
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩))

theorem qSignal_mem_vals {g : QEvCmd} (h : g ∈ t.qSignals) : g.v ∈ vals t g.ev := by
  unfold vals
  exact List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩)

theorem enc_mem_nodes {e : Nat} (h : e ∈ t.encs.map Prod.fst ∨ (∃ u ∈ t.fenceUpd, u.enc = e) ∨
    (∃ w ∈ t.fenceWait, w.enc = e) ∨ (∃ o ∈ t.ops, o.enc = e) ∨ ∃ m ∈ t.mlx, m.enc = e) :
    Node.enc e ∈ nodes t := by
  simp only [nodes, List.mem_append, List.mem_map]
  rcases h with h | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))

theorem ev_mem_nodes {ev v : Nat}
    (h : (∃ g ∈ t.signals, g.ev = ev ∧ g.v = v) ∨ (∃ h ∈ t.hostSig, h.ev = ev ∧ h.v = v) ∨
      (∃ g ∈ t.qSignals, g.ev = ev ∧ g.v = v)) :
    Node.ev ev v ∈ nodes t := by
  simp only [nodes, List.mem_append, List.mem_map]
  rcases h with ⟨x, hx, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)

theorem step_mem_nodes {s : Nat} (h : s ∈ stepTimes t) : Node.step s ∈ nodes t := by
  simp only [nodes, List.mem_append, List.mem_map]
  exact Or.inr ⟨s, h, rfl⟩

theorem commit_mem_steps {c : Nat} {ci : CBInfo} {s : Nat} (hc : ci ∈ (t.cb c).toList)
    (hs : ci.commit = some s) : s ∈ stepTimes t :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr
    ⟨(c, ci), lookup_mem t.cbs c ci (Option.mem_toList.mp hc), hs⟩))

/-- Every edge ends at a node of `nodes`. -/
theorem target_mem {bv : Bool} : ∀ {x y : Node}, GE t mw bv x y → y ∈ nodes t
  | .enc _, .enc _, h => by
    rcases h with ⟨_, _, _, _, w, hw, _, _, _, rfl, _⟩ | ⟨_, o, ho, rfl, _⟩ |
      ⟨_, _, _, m2, hm2, _, _, _, _, rfl, _⟩
    · exact enc_mem_nodes t (Or.inr (Or.inr (Or.inl ⟨w, hw, rfl⟩)))
    · exact enc_mem_nodes t (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, ho, rfl⟩))))
    · exact enc_mem_nodes t (Or.inr (Or.inr (Or.inr (Or.inr ⟨m2, hm2, rfl⟩))))
  | .enc _, .ev _ _, h => by
    rcases h with ⟨g, hg, rfl, rfl, _⟩ | ⟨g, hg, rfl, rfl, _⟩
    · exact ev_mem_nodes t (Or.inl ⟨g, hg, rfl, rfl⟩)
    · exact ev_mem_nodes t (Or.inr (Or.inr ⟨g, hg, rfl, rfl⟩))
  | .ev _ _, .ev _ _, h => by
    obtain ⟨_, rfl, _, _, hv⟩ := h
    exact ev_mem_nodes t (mem_vals t hv)
  | .ev _ _, .enc _, h => by
    rcases h with ⟨_, _, _, _, i, hi, _⟩ | ⟨_, _, _, _, _, i, hi, _⟩
    · exact enc_mem_nodes t (Or.inl (enc_mem_keys t hi))
    · exact enc_mem_nodes t (Or.inl (enc_mem_keys t hi))
  | .step _, .enc _, h => by
    obtain ⟨i, hi, _⟩ := h
    exact enc_mem_nodes t (Or.inl (enc_mem_keys t hi))
  | .step _, .ev _ _, h => by
    rcases h with ⟨g, hg, rfl, rfl, _⟩ | ⟨g, hg, _, rfl, rfl⟩ | ⟨g, hg, _, rfl, rfl⟩
    · exact ev_mem_nodes t (Or.inl ⟨g, hg, rfl, rfl⟩)
    · exact ev_mem_nodes t (Or.inr (Or.inl ⟨g, hg, rfl, rfl⟩))
    · exact ev_mem_nodes t (Or.inr (Or.inr ⟨g, hg, rfl, rfl⟩))
  | .enc _, .step _, h => h.elim
  | .ev _ _, .step _, h => h.elim
  | .step _, .step _, h => h.elim

/-- Every edge starts at a node of `nodes`. -/
theorem source_mem {bv : Bool} : ∀ {x y : Node}, GE t mw bv x y → x ∈ nodes t
  | .enc _, .enc _, h => by
    rcases h with ⟨_, _, u, hu, _, _, _, _, rfl, _⟩ | ⟨_, o, ho, _, uu, _, q, _, ⟨w, hw, _, rfl⟩ |
      ⟨_, r, hr, _, _, _, rfl, _⟩⟩ | ⟨_, m1, hm1, _, _, _, _, _, rfl, _⟩
    · exact enc_mem_nodes t (Or.inr (Or.inl ⟨u, hu, rfl⟩))
    · exact enc_mem_nodes t (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw, rfl⟩))))
    · exact enc_mem_nodes t (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))
    · exact enc_mem_nodes t (Or.inr (Or.inr (Or.inr (Or.inr ⟨m1, hm1, rfl⟩))))
  | .enc _, .ev _ _, h => by
    rcases h with ⟨_, _, _, _, i, hi, _⟩ | ⟨_, _, _, _, _, i, hi, _⟩
    · exact enc_mem_nodes t (Or.inl (enc_mem_keys t hi))
    · exact enc_mem_nodes t (Or.inl (enc_mem_keys t hi))
  | .ev _ _, .ev _ _, h => by
    obtain ⟨_, rfl, _, hv, _⟩ := h
    exact ev_mem_nodes t (mem_vals t hv)
  | .ev _ _, .enc _, h => by
    rcases h with ⟨w, _, rfl, hl, _⟩ | ⟨w, _, rfl, hl, _⟩
    · exact ev_mem_nodes t (mem_vals t (least_spec _ _ _ hl).1)
    · exact ev_mem_nodes t (mem_vals t (least_spec _ _ _ hl).1)
  | .step _, .enc _, h => by
    obtain ⟨_, _, c, hc, hs⟩ := h
    exact step_mem_nodes t (commit_mem_steps t hc hs)
  | .step _, .ev _ _, h => by
    rcases h with ⟨g, _, _, _, c, hc, hs⟩ | ⟨g, hg, rfl, _, _⟩ | ⟨g, hg, rfl, _, _⟩
    · exact step_mem_nodes t (commit_mem_steps t hc hs)
    · exact step_mem_nodes t (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)))
    · exact step_mem_nodes t (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
  | .enc _, .step _, h => h.elim
  | .ev _ _, .step _, h => h.elim
  | .step _, .step _, h => h.elim

theorem releases_mono {l : List Nat} {v w : Nat} (bv : Bool) (h : Releases false l v w) :
    Releases bv l v w := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · cases h
  · cases bv
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨rfl, (least_spec _ _ _ h).2.1⟩

/-- The exact graph is part of the generous one. -/
theorem ge_mono (bv : Bool) : ∀ x y, GE t mw false x y → GE t mw bv x y
  | .enc _, .enc _, h => by
    rcases h with h | h | ⟨hne, m1, h1, m2, h2, hu, hw, hf, he1, he2, hr⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hne, m1, h1, m2, h2, hu, hw, hf, he1, he2,
        fun v hv w hw' => releases_mono bv (hr v hv w hw')⟩)
  | .enc _, .ev _ _, h => h
  | .ev _ _, .ev _ _, h => absurd h.1 (by decide)
  | .ev _ _, .enc _, h => h
  | .step _, .enc _, h => h
  | .step _, .ev _ _, h => h
  | .enc _, .step _, h => h.elim
  | .ev _ _, .step _, h => h.elim
  | .step _, .step _, h => h.elim

theorem sigEnc_mem_vals {e ev v : Nat} (h : SigEnc t e ev v) : v ∈ vals t ev := by
  rcases h with ⟨g, hg, rfl, rfl, _⟩ | ⟨g, hg, rfl, rfl, _⟩
  · exact signal_mem_vals t hg
  · exact qSignal_mem_vals t hg

theorem stepEv_mem_vals {s ev v : Nat} (h : StepEv t s ev v) : v ∈ vals t ev := by
  rcases h with ⟨g, hg, rfl, rfl, _⟩ | ⟨g, hg, _, rfl, rfl⟩ | ⟨g, hg, _, rfl, rfl⟩
  · exact signal_mem_vals t hg
  · exact hostSig_mem_vals t hg
  · exact qSignal_mem_vals t hg

/-- From the node of a value that releases a wait to the encoders after the wait. -/
theorem ev_to_wait (bv : Bool) {ev v e : Nat} (hv : v ∈ vals t ev) (hw : WaitEnc t bv ev v e) :
    Star (GE t mw bv) (.ev ev v) (.enc e) := by
  have go : ∀ {wv : Nat}, Releases bv (vals t ev) v wv →
      (∀ m, least (vals t ev) wv = some m → GE t mw bv (.ev ev m) (.enc e)) →
      Star (GE t mw bv) (.ev ev v) (.enc e) := by
    intro wv hr hstep
    rcases hr with ⟨rfl, hle⟩ | ⟨rfl, hl⟩
    · obtain ⟨m, hm⟩ := least_exists _ _ _ hv hle
      obtain ⟨hm1, _, hm3⟩ := least_spec _ _ _ hm
      have hwait := hstep m hm
      rcases Nat.lt_or_eq_of_le (hm3 v hv hle) with hlt | heq
      · exact Star.tail (Star.single (show GE t mw true (.ev ev v) (.ev ev m) from
          ⟨rfl, rfl, hlt, hv, hm1⟩)) hwait
      · rw [← heq]; exact Star.single hwait
    · exact Star.single (hstep v hl)
  rcases hw with ⟨w, hw, hev, hr, ha⟩ | ⟨w, hw, hev, hr, ha⟩
  · exact go hr fun m hm => Or.inl ⟨w, hw, hev, hm, ha⟩
  · exact go hr fun m hm => Or.inr ⟨w, hw, hev, hm, ha⟩

theorem star_enc {r : Nat → Nat → Prop} {bv : Bool}
    (hr : ∀ a b, r a b → GE t mw bv (.enc a) (.enc b)) {e1 e2 : Nat} (h : Star r e1 e2) :
    Star (GE t mw bv) (.enc e1) (.enc e2) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih => exact Star.tail ih (hr _ _ hs)

theorem gpu_star (hn : DistinctN t) (hmw : ∀ o u, mwR o u = true → mw o u = true) (bv : Bool)
    {e1 e2 : Nat} (h : SpecGpu t mwR bv e1 e2) : Star (GE t mw bv) (.enc e1) (.enc e2) := by
  rcases h with h | ⟨ev, v, hsig, hwait⟩ | h | ⟨u, q, o1, o2, ⟨h1, h2, hne, hlt, hw⟩, rfl, rfl⟩
  · exact Star.single (Or.inl h)
  · exact Star.trans (Star.single (show GE t mw bv (.enc e1) (.ev ev v) from hsig))
      (ev_to_wait t mw bv (sigEnc_mem_vals t hsig) hwait)
  · exact Star.single (Or.inr (Or.inr h))
  · have hp : TPair t mw u q o1 o2 := ⟨h1, h2, hne, hlt, hw.imp (hmw _ _) (hmw _ _)⟩
    exact star_enc t mw (fun _ _ h => Or.inr (Or.inl h))
      (tracked_closure t mw hn (tkey t o2 + 1) o1 o2 (Nat.lt_succ_self _) hp)

theorem step_star (bv : Bool) {s e : Nat} (h : StepTo t bv s e) :
    Star (GE t mw bv) (.step s) (.enc e) := by
  rcases h with h | ⟨ev, v, hsev, hwait⟩
  · exact Star.single h
  · exact Star.trans (Star.single (show GE t mw bv (.step s) (.ev ev v) from hsev))
      (ev_to_wait t mw bv (stepEv_mem_vals t hsev) hwait)

/-- A spec chain is a path of exact GPU edges, or reaches an encoder `x` whose command buffer
was seen done before a host step from which a path of exact edges leads to the end. -/
theorem chain_inv (hn : DistinctN t) (hmw : ∀ o u, mwR o u = true → mw o u = true)
    (hc : Causal t mw tm) {e1 e2 : Nat} (hp : Plus (SpecE t mwR tm false) e1 e2) :
    Star (GE t mw false) (.enc e1) (.enc e2) ∨
    ∃ x, ∃ ix ∈ (t.enc x).toList, ∃ h ∈ tm ix.cb, ∃ s ∈ stepTimes t, h < s ∧
      Star (GE t mw false) (.enc e1) (.enc x) ∧ Star (GE t mw false) (.step s) (.enc e2) := by
  induction hp with
  | single hs =>
    cases hs with
    | gpu hg => exact Or.inl (gpu_star t mw mwR hn hmw false hg)
    | host hh =>
      obtain ⟨i1, hi1, h, hh, s, hs, hlt, hst⟩ := hh
      exact Or.inr ⟨_, i1, hi1, h, hh, s, hs, hlt, Star.refl _, step_star t mw false hst⟩
  | tail _ hs ih =>
    rcases ih with ih | ⟨x, ix, hix, h, hh, s, hs', hlt, hx, hy⟩
    · cases hs with
      | gpu hg => exact Or.inl (Star.trans ih (gpu_star t mw mwR hn hmw false hg))
      | host hh =>
        obtain ⟨i1, hi1, h, hh, s, hs, hlt, hst⟩ := hh
        exact Or.inr ⟨_, i1, hi1, h, hh, s, hs, hlt, ih, step_star t mw false hst⟩
    · cases hs with
      | gpu hg =>
        exact Or.inr ⟨x, ix, hix, h, hh, s, hs', hlt, hx,
          Star.trans hy (gpu_star t mw mwR hn hmw false hg)⟩
      | host hh2 =>
        obtain ⟨i2, hi2, h2, hh2, s2, hs2, hlt2, hst2⟩ := hh2
        have := hc s _ hy i2 hi2 h2 hh2
        exact Or.inr ⟨x, ix, hix, h, hh, s2, hs2, by omega, hx, step_star t mw false hst2⟩

/-- The checker's search finds every spec chain between operations of different encoders, in
the forward graph and in the reverse one. -/
theorem reach_found (hwf : OpWf t) (hn : DistinctN t)
    (hmw : ∀ o u, mwR o u = true → mw o u = true) (hc : Causal t mw tm) {a b : Op}
    (hb : b ∈ t.ops) (hne : a.enc ≠ b.enc) (hp : Plus (SpecE t mwR tm false) a.enc b.enc)
    (bv : Bool) : ReachR t mw (Star (GE t mw bv)) bv tm a b := by
  rcases chain_inv t mw mwR tm hn hmw hc hp with h | ⟨x, ix, hix, h, hh, s, hs, hlt, hax, hsb⟩
  · rcases Star.head_cases h with he | ⟨z, hz, hzb⟩
    · exact absurd (Node.enc.inj he) hne
    · exact Or.inl ⟨z, target_mem t mw hz, ge_mono t mw bv _ _ hz,
        Star.mono (ge_mono t mw bv) hzb⟩
  · refine Or.inr ⟨x, enc_mem_keys t hix, Star.mono (ge_mono t mw bv) hax, ix, hix, ?_, h, hh,
      Or.inr ⟨s, hs, hlt, Star.mono (ge_mono t mw bv) hsb⟩⟩
    intro hcb
    obtain ⟨ib, hib, hibcb⟩ := hwf b hb
    have := hc s b.enc hsb ib hib h (by rw [hibcb, ← hcb]; exact hh)
    omega

/-- The pre-test `MayReachR` is a necessary condition: it holds for every reverse spec chain. -/
theorem may_found (hwf : OpWf t) (hn : DistinctN t)
    (hmw : ∀ o u, mwR o u = true → mw o u = true) (hc : Causal t mw tm) {a b : Op}
    (hb : b ∈ t.ops) (hcb : CommittedAfter t b) (hp : Plus (SpecE t mwR tm false) b.enc a.enc) :
    MayReachR t (Star (GE t mw false)) b a := by
  obtain ⟨ib, hib, hibcb⟩ := hwf b hb
  rcases chain_inv t mw mwR tm hn hmw hc hp with h | ⟨x, ix, hix, h, hh, s, hs, hlt, hbx, hsa⟩
  · exact Or.inl ⟨ib, hib, (b.enc, ib), lookup_mem t.encs b.enc ib (Option.mem_toList.mp hib),
      Nat.le_refl _, h⟩
  · obtain ⟨c, hc', k, hk, hbk⟩ := hcb
    have hstep : GE t mw false (.step k) (.enc b.enc) :=
      ⟨ib, hib, c, by rw [hibcb]; exact hc', Option.mem_toList.mp hk⟩
    have := hc k x (Star.trans (Star.single hstep) hbx) ix hix h hh
    exact Or.inr ⟨s, hs, by omega, hsa⟩

/-! ## Metal 4 stage-exact intra-encoder barrier chain lemmas -/

private def bitSub (a b : Nat) : Prop := ∀ k, a.testBit k = true → b.testBit k = true

private theorem bitSub_refl (a : Nat) : bitSub a a := fun _ h => h
private theorem bitSub_trans {a b c : Nat} (h1 : bitSub a b) (h2 : bitSub b c) : bitSub a c :=
  fun k hk => h2 k (h1 k hk)
private theorem bitSub_or_left (a b : Nat) : bitSub a (a ||| b) := by
  intro k hk; simp [Nat.testBit_or, hk]
private theorem bitSub_or_right (a b : Nat) : bitSub b (a ||| b) := by
  intro k hk; simp [Nat.testBit_or, hk]
private theorem bitSub_or_mono {a1 a2 b1 b2 : Nat} (h1 : bitSub a1 a2) (h2 : bitSub b1 b2) :
    bitSub (a1 ||| b1) (a2 ||| b2) := by
  intro k hk
  simp only [Nat.testBit_or, Bool.or_eq_true] at hk ⊢
  rcases hk with h | h
  · exact Or.inl (h1 k h)
  · exact Or.inr (h2 k h)

private theorem and_ne_zero_iff (a b : Nat) : (a &&& b) ≠ 0 ↔ ∃ k, a.testBit k = true ∧ b.testBit k = true := by
  constructor
  · intro h
    refine Classical.byContradiction fun hnone => h ?_
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
  · rintro ⟨k, ha, hb⟩ heq
    have := congrArg (·.testBit k) heq
    simp [Nat.testBit_and, ha, hb] at this

private theorem and_ne_zero_mono {a1 a2 b : Nat} (hsub : bitSub a1 a2) (h : (a1 &&& b) ≠ 0) :
    (a2 &&& b) ≠ 0 := by
  obtain ⟨k, h1, h2⟩ := (and_ne_zero_iff a1 b).mp h
  exact (and_ne_zero_iff a2 b).mpr ⟨k, hsub k h1, h2⟩

private theorem m4StageStep_ge (init r : Nat) (br : Barrier) : bitSub r (m4StageStep init r br) := by
  unfold m4StageStep; split
  · exact bitSub_or_left _ _
  · exact bitSub_refl _

private theorem m4StageStep_mono {init1 init2 r1 r2 : Nat} (hi : bitSub init1 init2)
    (hr : bitSub r1 r2) (br : Barrier) : bitSub (m4StageStep init1 r1 br) (m4StageStep init2 r2 br) := by
  unfold m4StageStep
  split
  · rename_i h1
    have h1' : ((init1 ||| r1) &&& br.after) ≠ 0 := by simpa [bne_iff_ne] using h1
    have h2 : ((init2 ||| r2) &&& br.after) ≠ 0 := and_ne_zero_mono (bitSub_or_mono hi hr) h1'
    have h2b : (((init2 ||| r2) &&& br.after) != 0) = true := by simpa [bne_iff_ne] using h2
    rw [ite_eq_left h2b]
    exact bitSub_or_mono hr (bitSub_refl _)
  · exact bitSub_trans hr (m4StageStep_ge init2 r2 br)

private theorem foldl_m4StageStep_ge (init : Nat) : ∀ (l : List Barrier) (r : Nat),
    bitSub r (l.foldl (m4StageStep init) r)
  | [], r => bitSub_refl r
  | br :: l, r => bitSub_trans (m4StageStep_ge init r br) (foldl_m4StageStep_ge init l _)

private theorem foldl_m4StageStep_mono {init1 init2 : Nat} (hi : bitSub init1 init2) :
    ∀ (l : List Barrier) {r1 r2 : Nat}, bitSub r1 r2 →
      bitSub (l.foldl (m4StageStep init1) r1) (l.foldl (m4StageStep init2) r2)
  | [], _, _, hr => hr
  | br :: l, _, _, hr => foldl_m4StageStep_mono hi l (m4StageStep_mono hi hr br)

private theorem foldl_m4StageStep_sublist (init : Nat) : ∀ {l1 l2 : List Barrier} {r : Nat},
    l1.Sublist l2 → bitSub (l1.foldl (m4StageStep init) r) (l2.foldl (m4StageStep init) r)
  | _, _, _, .slnil => bitSub_refl _
  | _, _, r, .cons br h =>
    bitSub_trans (foldl_m4StageStep_sublist init h)
      (foldl_m4StageStep_mono (bitSub_refl init) _ (m4StageStep_ge init r br))
  | _, _, _, .cons_cons _ h => by
    simp only [List.foldl_cons]
    exact foldl_m4StageStep_sublist init h

private theorem mem_insBar (x y : Barrier) : ∀ (l : List Barrier),
    y ∈ insBar x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insBar]
  | z :: l => by
    unfold insBar
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insBar x y l]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem mem_sortBars (y : Barrier) : ∀ (l : List Barrier), y ∈ sortBars l ↔ y ∈ l
  | [] => by simp [sortBars]
  | x :: l => by simp [sortBars, mem_insBar, mem_sortBars y l]

private theorem insBar_pairwise (x : Barrier) : ∀ {l : List Barrier},
    l.Pairwise (fun a b => a.n ≤ b.n) → (insBar x l).Pairwise (fun a b => a.n ≤ b.n)
  | [], _ => List.pairwise_singleton _ _
  | y :: l, hp => by
    unfold insBar
    split
    · rename_i hxy
      have hp' := List.pairwise_cons.mp hp
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hp⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (hp'.1 z hz)
    · rename_i hxy
      have hp' := List.pairwise_cons.mp hp
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insBar_pairwise x hp'.2⟩
      rcases (mem_insBar x z l).mp hz with rfl | hz
      · omega
      · exact hp'.1 z hz

private theorem sortBars_pairwise : ∀ (l : List Barrier), (sortBars l).Pairwise (fun a b => a.n ≤ b.n)
  | [] => List.Pairwise.nil
  | x :: l => insBar_pairwise x (sortBars_pairwise l)

private theorem filter_split_lt {l : List Barrier} (hp : l.Pairwise (fun a b => a.n ≤ b.n))
    {lo mid hi : Nat} (h1 : lo < mid) (h2 : mid < hi) :
    ∃ l1 l2, l.filter (fun br => decide (lo < br.n) && decide (br.n < hi)) = l1 ++ l2 ∧
      (l.filter (fun br => decide (lo < br.n) && decide (br.n < mid))).Sublist l1 ∧
      (l.filter (fun br => decide (mid < br.n) && decide (br.n < hi))).Sublist l2 := by
  induction l with
  | nil => exact ⟨[], [], rfl, .slnil, .slnil⟩
  | cons x l ih =>
    have hp' := List.pairwise_cons.mp hp
    obtain ⟨l1, l2, heq, hs1, hs2⟩ := ih hp'.2
    by_cases hx : lo < x.n ∧ x.n < hi
    · have hfx : (decide (lo < x.n) && decide (x.n < hi)) = true := by simp [hx.1, hx.2]
      by_cases hxm : x.n < mid
      · have hfm1 : (decide (lo < x.n) && decide (x.n < mid)) = true := by simp [hx.1, hxm]
        have hfm2 : (decide (mid < x.n) && decide (x.n < hi)) = false := by simp; omega
        refine ⟨x :: l1, l2, by simp [hfx, heq], ?_, ?_⟩
        · rw [List.filter_cons, hfm1]; exact .cons_cons x hs1
        · rw [List.filter_cons, hfm2]; exact hs2
      · have hfm1 : (decide (lo < x.n) && decide (x.n < mid)) = false := by simp; omega
        have hl1nil : l.filter (fun br => decide (lo < br.n) && decide (br.n < mid)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have := hp'.1 y hy
          simp; omega
        by_cases hxm2 : mid < x.n
        · have hfm2 : (decide (mid < x.n) && decide (x.n < hi)) = true := by simp [hxm2, hx.2]
          refine ⟨[], x :: (l1 ++ l2), by simp [hfx, heq], ?_, ?_⟩
          · rw [List.filter_cons, hfm1, hl1nil]; exact .slnil
          · rw [List.filter_cons, hfm2]
            exact .cons_cons x (List.Sublist.trans hs2 (List.sublist_append_right l1 l2))
        · have hfm2 : (decide (mid < x.n) && decide (x.n < hi)) = false := by simp; omega
          refine ⟨[], x :: (l1 ++ l2), by simp [hfx, heq], ?_, ?_⟩
          · rw [List.filter_cons, hfm1, hl1nil]; exact .slnil
          · rw [List.filter_cons, hfm2]
            exact .cons x (List.Sublist.trans hs2 (List.sublist_append_right l1 l2))
    · have hfx : (decide (lo < x.n) && decide (x.n < hi)) = false := by simp; omega
      have hfm1 : (decide (lo < x.n) && decide (x.n < mid)) = false := by simp; omega
      have hfm2 : (decide (mid < x.n) && decide (x.n < hi)) = false := by simp; omega
      refine ⟨l1, l2, by simp [hfx, heq], ?_, ?_⟩
      · rw [List.filter_cons, hfm1]; exact hs1
      · rw [List.filter_cons, hfm2]; exact hs2

/-- A single stage- and visibility-effective Metal 4 intra-encoder barrier establishes
`M4BarrierBetween`. -/
theorem m4BarrierBetween_single {a b : Op} {br : Barrier} (_he : a.enc = b.enc)
    (hbr : br ∈ t.barriers) (hbe : br.enc = a.enc) (h1 : a.n < br.n) (h2 : br.n < b.n)
    (hm4 : br.m4 = true) (hvis : br.visOk = true)
    (ha : (br.after &&& a.stage) != 0) (hb : (br.before &&& b.stage) != 0) :
    M4BarrierBetween t a b := by
  have hmem : br ∈ (m4BarsEnc t a.enc).filter fun x => decide (a.n < x.n) && decide (x.n < b.n) := by
    rw [List.mem_filter]
    refine ⟨(mem_sortBars br _).mpr (List.mem_filter.mpr ⟨hbr, by simp [hbe, hm4, hvis]⟩),
      by simp [h1, h2]⟩
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hmem
  unfold M4BarrierBetween m4ReachStages
  rw [hsplit, List.foldl_append, List.foldl_cons]
  have hfire : ((a.stage ||| l1.foldl (m4StageStep a.stage) 0) &&& br.after) ≠ 0 := by
    have ha' : (a.stage &&& br.after) ≠ 0 := by rw [Nat.and_comm]; simpa [bne_iff_ne] using ha
    exact and_ne_zero_mono (bitSub_or_left _ _) ha'
  have hstep : bitSub br.before (m4StageStep a.stage (l1.foldl (m4StageStep a.stage) 0) br) := by
    let r0 := l1.foldl (m4StageStep a.stage) 0
    have hfb : (((a.stage ||| r0) &&& br.after) != 0) = true := by simpa [bne_iff_ne] using hfire
    show bitSub br.before (if (((a.stage ||| r0) &&& br.after) != 0) = true then r0 ||| br.before else r0)
    rw [ite_eq_left hfb]
    exact bitSub_or_right _ _
  have hfin : bitSub br.before (l2.foldl (m4StageStep a.stage)
      (m4StageStep a.stage (l1.foldl (m4StageStep a.stage) 0) br)) :=
    bitSub_trans hstep (foldl_m4StageStep_ge a.stage l2 _)
  have hb' : (br.before &&& b.stage) ≠ 0 := by simpa [bne_iff_ne] using hb
  exact by simpa [bne_iff_ne] using and_ne_zero_mono hfin hb'

/-- Transitivity of stage-exact Metal 4 intra-encoder barrier chains across a single-stage
intermediate operation `c` (`c.stage = 1 <<< k`). -/
theorem m4BarrierBetween_trans {a c b : Op} (he1 : a.enc = c.enc) (_he2 : c.enc = b.enc)
    (hl1 : a.n < c.n) (hl2 : c.n < b.n) (hcs : ∃ k, c.stage = 1 <<< k)
    (h1 : M4BarrierBetween t a c) (h2 : M4BarrierBetween t c b) :
    M4BarrierBetween t a b := by
  have hp := sortBars_pairwise (t.barriers.filter fun br => br.enc == a.enc && br.m4 && br.visOk)
  obtain ⟨l1, l2, hsplit, hs1, hs2⟩ := filter_split_lt hp hl1 hl2
  have h1' : bitSub c.stage (l1.foldl (m4StageStep a.stage) 0) := by
    obtain ⟨k, hk⟩ := hcs
    have hne : (m4ReachStages t a.enc a.n c.n a.stage &&& (1 <<< k)) ≠ 0 := by
      rw [← hk]; simpa [M4BarrierBetween, bne_iff_ne] using h1
    obtain ⟨j, hj1, hj2⟩ := (and_ne_zero_iff _ _).mp hne
    have hjk : j = k := by
      have : (1 <<< k).testBit j = decide (j = k) := by
        rw [Nat.testBit_shiftLeft]; cases Nat.lt_or_ge j k with
        | inl h => simp [Nat.not_le_of_lt h, Nat.ne_of_lt h]
        | inr h =>
          have : (1 : Nat).testBit (j - k) = decide (j - k = 0) := by
            cases hjk : j - k with
            | zero => simp
            | succ m => simp [Nat.testBit_succ]
          rw [this]; by_cases hEq : j = k <;> simp [h, hEq] <;> omega
      rw [this] at hj2; simpa using hj2
    subst hjk
    have hsub1 := foldl_m4StageStep_sublist a.stage (r := 0) hs1
    intro m hm
    rw [hk] at hm
    have hmk : m = j := by
      have : (1 <<< j).testBit m = decide (m = j) := by
        rw [Nat.testBit_shiftLeft]; cases Nat.lt_or_ge m j with
        | inl h => simp [Nat.not_le_of_lt h, Nat.ne_of_lt h]
        | inr h =>
          have : (1 : Nat).testBit (m - j) = decide (m - j = 0) := by
            cases hmj : m - j with
            | zero => simp
            | succ p => simp [Nat.testBit_succ]
          rw [this]; by_cases hEq : m = j <;> simp [h, hEq] <;> omega
      rw [this] at hm; simpa using hm
    subst hmk
    exact hsub1 m hj1
  have hstep2 : ∀ (l : List Barrier) (r1 r2 : Nat), bitSub c.stage r2 → bitSub r1 r2 →
      bitSub (l.foldl (m4StageStep c.stage) r1) (l.foldl (m4StageStep a.stage) r2) := by
    intro l
    induction l with
    | nil => intro r1 r2 _ hr; exact hr
    | cons br l ih =>
      intro r1 r2 hc2 hr
      apply ih
      · exact bitSub_trans hc2 (m4StageStep_ge a.stage r2 br)
      · unfold m4StageStep
        split
        · rename_i hf
          have hf' : ((c.stage ||| r1) &&& br.after) ≠ 0 := by simpa [bne_iff_ne] using hf
          have hsub : bitSub (c.stage ||| r1) (a.stage ||| r2) := by
            intro k hk
            simp only [Nat.testBit_or, Bool.or_eq_true] at hk ⊢
            rcases hk with h | h
            · exact Or.inr (hc2 k h)
            · exact Or.inr (hr k h)
          have hf2 := and_ne_zero_mono hsub hf'
          have hf2b : (((a.stage ||| r2) &&& br.after) != 0) = true := by simpa [bne_iff_ne] using hf2
          rw [ite_eq_left hf2b]
          exact bitSub_or_mono hr (bitSub_refl _)
        · exact bitSub_trans hr (m4StageStep_ge a.stage r2 br)
  have hreach2 : bitSub (m4ReachStages t a.enc c.n b.n c.stage)
      (l2.foldl (m4StageStep a.stage) (l1.foldl (m4StageStep a.stage) 0)) := by
    have hs2' := foldl_m4StageStep_sublist c.stage (r := 0) hs2
    exact bitSub_trans hs2' (hstep2 l2 0 _ h1' (fun k hk => by simp at hk))
  have hb2 : (m4ReachStages t a.enc c.n b.n c.stage &&& b.stage) ≠ 0 := by
    rw [he1]; simpa [M4BarrierBetween, bne_iff_ne] using h2
  unfold M4BarrierBetween m4ReachStages m4BarsEnc
  rw [hsplit, List.foldl_append]
  exact by simpa [bne_iff_ne] using and_ne_zero_mono hreach2 hb2

/-- Chains inside one encoder reduce to one rule between the two ends. -/
theorem intra_complete {u : Nat} {a b : Op} (h : Plus (IntraE t u) a b) :
    a.enc = b.enc ∧ a.n < b.n ∧ IntraOrdered t a b u := by
  have key : ∀ {a b}, IntraE t u a b → a.enc = b.enc ∧ a.n < b.n ∧
      (∀ i ∈ (t.enc a.enc).toList, i.compute = false ∨ (i.concurrent = false ∧ ¬ InCall t a b) ∨
        BarrierBetween t a b u ∨ (M4BarrierBetween t a b ∧ (∃ k, b.stage = 1 <<< k))) := by
    intro a b hab
    cases hab with
    | blit he hi hc hlt =>
      refine ⟨he, hlt, fun i' hi' => ?_⟩
      rw [hi] at hi'; simp at hi'; subst hi'; exact Or.inl hc
    | serial he hi hc hlt hcall =>
      refine ⟨he, hlt, fun i' hi' => ?_⟩
      rw [hi] at hi'; simp at hi'; subst hi'; exact Or.inr (Or.inl ⟨hc, hcall⟩)
    | barrier he hbr hbe h1 h2 hm4 hcov =>
      exact ⟨he, Nat.lt_trans h1 h2, fun _ _ => Or.inr (Or.inr (Or.inl ⟨_, hbr, hbe, h1, h2, hm4, hcov⟩))⟩
    | m4barrier he hbr hbe h1 h2 hm4 hvis ha hb _ hbs =>
      exact ⟨he, Nat.lt_trans h1 h2, fun _ _ =>
        Or.inr (Or.inr (Or.inr ⟨m4BarrierBetween_single t he hbr hbe h1 h2 hm4 hvis ha hb, hbs⟩))⟩
  have hstrong : a.enc = b.enc ∧ a.n < b.n ∧
      (∀ i ∈ (t.enc a.enc).toList, i.compute = false ∨ (i.concurrent = false ∧ ¬ InCall t a b) ∨
        BarrierBetween t a b u ∨ (M4BarrierBetween t a b ∧ (∃ k, b.stage = 1 <<< k))) := by
    induction h with
    | single hab => exact key hab
    | @tail c b' _ hcb ih =>
      obtain ⟨he1, hl1, ho1⟩ := ih
      obtain ⟨he2, hl2, ho2⟩ := key hcb
      refine ⟨he1.trans he2, Nat.lt_trans hl1 hl2, fun i hi => ?_⟩
      rcases ho1 i hi with h | ⟨hc1, hn1⟩ | ⟨br, hbr, hbe, h1, h2, hm4, hcov⟩ | ⟨hm1, hcs⟩
      · exact Or.inl h
      · rcases ho2 i (he1 ▸ hi) with h | ⟨hc2, hn2⟩ | ⟨br, hbr, hbe, h1, h2, hm4, hcov⟩ | ⟨hm2, hbs⟩
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨hc1, fun ⟨cl, hm, hce, hlo, hhi⟩ => hn1 ⟨cl, hm, hce, hlo, ?_⟩⟩)
          omega
        · exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe.trans he1.symm, Nat.lt_trans hl1 h1, h2, hm4, hcov⟩))
        · -- serial encoder before c, Metal 4 barrier after c: in a serial encoder ¬InCall holds
          -- or use m4BarrierBetween? Wait: Metal 4 encoders are always concurrent, so serial + m4barrier
          -- still satisfies serial if not InCall; check ho1 vs ho2:
          -- actually `serial` only holds when i.concurrent = false, which already holds if ¬InCall a b'
          -- Wait: if InCall a b' and ¬InCall a c, then c.n > hi so b'.n > hi, contradiction!
          refine Or.inr (Or.inl ⟨hc1, fun ⟨cl, hm, hce, hlo, hhi⟩ => hn1 ⟨cl, hm, hce, hlo, ?_⟩⟩)
          omega
      · exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe, h1, Nat.lt_trans h2 hl2, hm4, hcov⟩))
      · rcases ho2 i (he1 ▸ hi) with h | ⟨hc2, hn2⟩ | ⟨br, hbr, hbe, h1, h2, hm4, hcov⟩ | ⟨hm2, hbs⟩
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨hc2, fun ⟨cl, hm, hce, hlo, hhi⟩ => hn2 ⟨cl, hm, hce.trans he1, ?_, hhi⟩⟩)
          omega
        · exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe.trans he1.symm, Nat.lt_trans hl1 h1, h2, hm4, hcov⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨m4BarrierBetween_trans t he1 he2 hl1 hl2 hcs hm1 hm2, hbs⟩))
  exact ⟨hstrong.1, hstrong.2.1, fun i hi => by
    rcases hstrong.2.2 i hi with h | h | h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))⟩

/-- An operation-level chain is a chain inside one encoder or a chain of encoder edges. -/
theorem op_chain {tm : Nat → List Nat} {bv : Bool} {u : Nat} {a b : Op}
    (h : Plus (OpE t mwR tm bv u) a b) :
    Plus (IntraE t u) a b ∨ Plus (SpecE t mwR tm bv) a.enc b.enc := by
  induction h with
  | single hs =>
    cases hs with
    | intra hi => exact Or.inl (Plus.single hi)
    | cross _ hs => exact Or.inr hs
  | @tail c b' _ hcb ih =>
    cases hcb with
    | intra hi =>
      have hce := (intra_complete t (Plus.single hi)).1
      rcases ih with hl | hl
      · exact Or.inl (Plus.tail hl hi)
      · rw [hce] at hl; exact Or.inr hl
    | cross _ hs =>
      rcases ih with hl | hl
      · rw [(intra_complete t hl).1]; exact Or.inr hs
      · exact Or.inr (Plus.trans hl hs)

/-- **Completeness of the hazard checker.** Under the hypotheses, every spec chain from `a` to
`b` is found: inside one encoder by `IntraOrdered`, between encoders by the search `ReachR` of
the forward graph (`bv = true`) and of the reverse one (`bv = false`). -/
theorem checker_complete (hwf : OpWf t) (hn : DistinctN t)
    (hmw : ∀ o u, mwR o u = true → mw o u = true) (hc : Causal t mw tm)
    (hacyc : Acyclic t mwR tm) {u : Nat} {a b : Op} (hb : b ∈ t.ops)
    (h : Plus (OpE t mwR tm false u) a b) (bv : Bool) :
    (a.enc = b.enc ∧ IntraOrdered t a b u) ∨
    (a.enc ≠ b.enc ∧ ReachR t mw (Star (GE t mw bv)) bv tm a b) := by
  rcases op_chain t mwR h with hi | hs
  · exact Or.inl ⟨(intra_complete t hi).1, (intra_complete t hi).2.2⟩
  · have hne : a.enc ≠ b.enc := by
      intro he; rw [he] at hs; exact hacyc _ hs
    exact Or.inr ⟨hne, reach_found t mw mwR tm hwf hn hmw hc hb hne hs bv⟩

/-- A reverse chain (`b`, encoded after `a`, before `a`) is found by the reverse check. -/
theorem reverse_complete (hwf : OpWf t) (hn : DistinctN t)
    (hmw : ∀ o u, mwR o u = true → mw o u = true) (hc : Causal t mw tm)
    (hacyc : Acyclic t mwR tm) {u : Nat} {a b : Op} (ha : a ∈ t.ops) (hb : b ∈ t.ops)
    (hlt : a.n < b.n) (hcb : CommittedAfter t b) (h : Plus (OpE t mwR tm false u) b a) :
    MayReachR t (Star (GE t mw false)) b a ∧ ReachR t mw (Star (GE t mw false)) false tm b a := by
  rcases op_chain t mwR h with hi | hs
  · exact absurd (intra_complete t hi).2.1 (Nat.lt_asymm hlt)
  · have hne : b.enc ≠ a.enc := by
      intro he; rw [he] at hs; exact hacyc _ hs
    exact ⟨may_found t mw mwR tm hwf hn hmw hc hb hcb hs,
      reach_found t mw mwR tm hwf hn hmw hc ha hne hs false⟩

end Complete

/-! ## The verdict -/

section Outcomes
variable (t : Trace) (mw mwR : Op → Nat → Bool)

/-- **Program-visible synchronisation is found.** A chain of fences, events, tracked resources
and host synchronisation the program saw, in either direction, makes the verdict "ordered". -/
theorem ordered_complete (hwf : OpWf t) (hn : DistinctN t)
    (hmw : ∀ o u, mwR o u = true → mw o u = true) (hc : Causal t mw (hostTimes t))
    (hacyc : Acyclic t mwR (hostTimes t)) {u : Nat} {a b : Op} (ha : a ∈ t.ops)
    (hb : b ∈ t.ops) (hlt : a.n < b.n) (hcb : CommittedAfter t b)
    (h : Plus (OpE t mwR (hostTimes t) false u) a b ∨ Plus (OpE t mwR (hostTimes t) false u) b a) :
    verdict t mw a b u = .ordered := by
  unfold verdict verdictR
  split
  · rfl
  rename_i hno
  exfalso; apply hno
  rcases h with h | h
  · rcases checker_complete t mw mwR _ hwf hn hmw hc hacyc hb h true with h | ⟨hne, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hne, Or.inr (Or.inl h)⟩)
  · exact Or.inr (Or.inl (reverse_complete t mw mwR _ hwf hn hmw hc hacyc ha hb hlt hcb h))

/-- **Stage-exact, position-exact, visibility-aware Metal 4 cross-encoder synchronisation is found.**
Any direct Metal 4 queue barrier or fence chain ordering `a` before `b` (or `b` before `a`) makes
`verdict` "ordered". -/
theorem m4Direct_ordered {a b : Op} {u : Nat} (hc : hasM4Cross t = true) (hne : a.enc ≠ b.enc)
    (h : m4Direct t a b = true ∨ m4Direct t b a = true) :
    verdict t mw a b u = .ordered := by
  unfold verdict verdictR
  split
  · rfl
  rename_i hno
  exfalso; apply hno
  rcases h with h | h
  · exact Or.inl (Or.inr ⟨hne, Or.inr (Or.inr ⟨hc, hne, Or.inl h⟩)⟩)
  · exact Or.inr (Or.inr ⟨hc, hne.symm, Or.inl h⟩)

/-- **Zero false positives for "unordered".** A pair (`a` encoded before `b`) whose verdict is
"unordered" — the only pairs that can become DEFINITE — is ordered by no spec chain or Metal 4
cross-encoder ordering (`M4Ord`) in either direction, even through completions only the recorder
saw, provided the trace meets the hypotheses. -/
theorem definite_sound (hwf : OpWf t) (hn : DistinctN t)
    (hmw : ∀ o u, mwR o u = true → mw o u = true) (hc : Causal t mw (laxTimes t))
    (hacyc : Acyclic t mwR (laxTimes t)) {u : Nat} {a b : Op} (ha : a ∈ t.ops) (hb : b ∈ t.ops)
    (hlt : a.n < b.n) (hcb : CommittedAfter t b) (hv : verdict t mw a b u = .unordered) :
    ¬ Plus (OpE t mwR (laxTimes t) false u) a b ∧ ¬ Plus (OpE t mwR (laxTimes t) false u) b a ∧
      ¬ M4Ord t mw (Star (GE t mw true)) true (laxTimes t) a b ∧
      ¬ M4Ord t mw (Star (GE t mw false)) false (laxTimes t) b a := by
  unfold verdict verdictR at hv
  split at hv
  · cases hv
  rename_i h1
  split at hv
  · cases hv
  rename_i h2
  refine ⟨fun h => ?_, fun h => ?_, fun hm => ?_, fun hm => ?_⟩
  · rcases checker_complete t mw mwR _ hwf hn hmw hc hacyc hb h true with h | ⟨hne, h⟩
    · exact h1 (Or.inl (Or.inl h))
    · by_cases hs : Shortcut t a b u
      · exact h1 (Or.inl (Or.inr ⟨hne, Or.inl hs⟩))
      · exact h2 (Or.inl ⟨hne, hs, Or.inl h⟩)
  · exact h2 (Or.inr (Or.inl (reverse_complete t mw mwR _ hwf hn hmw hc hacyc ha hb hlt hcb h)))
  · by_cases hs : Shortcut t a b u
    · exact h1 (Or.inl (Or.inr ⟨hm.2.1, Or.inl hs⟩))
    · exact h2 (Or.inl ⟨hm.2.1, hs, Or.inr hm⟩)
  · exact h2 (Or.inr (Or.inr hm))

/-- **A Metal 3 barrier with `MTLBarrierScopeTextures` orders two operations on a texture.** -/
theorem texBarrier_scope_ordered {a b : Op} {u : Nat} {br : Barrier}
    (ht : t.isTex u = true) (he : a.enc = b.enc) (hbr : br ∈ t.barriers) (hbe : br.enc = a.enc)
    (h1 : a.n < br.n) (h2 : br.n < b.n) (hm4 : br.m4 = false) (hbt : br.textures = true) :
    IntraE t u a b :=
  IntraE.barrier he hbr hbe h1 h2 hm4 (Or.inl (by simp [Barrier.coversScope, ht, hbt]))

/-- **A buffer-scope-only Metal 3 barrier does not order two concurrent operations on a texture.**
If a concurrent compute encoder has only Metal 3 barriers lacking `MTLBarrierScopeTextures` and not
listing `u` as a resource between `a` and `b` (and no Metal 4 barrier), `IntraE t u a b` does not
hold. -/
theorem texBarrier_bufferScope_insufficient {a b : Op} {u : Nat} {i : EncInfo}
    (ht : t.isTex u = true) (hi : t.enc a.enc = some i) (hcomp : i.compute = true)
    (hconc : i.concurrent = true)
    (hbars : ∀ br ∈ t.barriers, br.enc = a.enc → a.n < br.n → br.n < b.n →
      br.m4 = false ∧ br.textures = false ∧ u ∉ br.res) :
    ¬ IntraE t u a b := by
  intro h
  cases h with
  | blit _ hi' hc _ => rw [hi] at hi'; cases hi'; simp [hcomp] at hc
  | serial _ hi' hc _ _ => rw [hi] at hi'; cases hi'; simp [hconc] at hc
  | barrier _ hbr hbe h1 h2 _ hcov =>
    obtain ⟨_, hbt, hnr⟩ := hbars _ hbr hbe h1 h2
    rcases hcov with hcs | hmem
    · simp [Barrier.coversScope, ht, hbt] at hcs
    · exact hnr hmem
  | m4barrier _ hbr hbe h1 h2 hm4 _ _ _ _ _ =>
    obtain ⟨hm4f, _, _⟩ := hbars _ hbr hbe h1 h2
    simp [hm4] at hm4f

end Outcomes

end AIRLean.CmdOrder
