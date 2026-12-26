/-!
# Ordering of GPU commands — runtime definitions

Core trace types, checker relations, decidability instances, Metal 4 stage/position/visibility
orderings, and monotonicity checks decoupled from the completeness and soundness proofs in
`AIRLean.Hazard.CmdOrder`.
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

/-! ## Trace model (`AIRLean.Rec.Trace`, `Cmd.HazardCheck`) -/

/-- A command buffer (`Trace.cbs` entry). `q = 0`: queue unknown. -/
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

/-- The least element of `l` that is `≥ w`. -/
def least : List Nat → Nat → Option Nat
  | [], _ => none
  | v :: l, w =>
    if w ≤ v then
      match least l w with
      | some u => some (min u v)
      | none => some v
    else least l w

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
(`host_wait`), or saw a shared event reach a non-zero value `c` (with all of `c`'s encoders
created before the signal, and `c` committed before the host read) or its queue after `c`'s
commit signalled, when no other unordered signal on that event could have raised it to that
value first (`hostEvSafe`). -/
def hostTimes (c : Nat) : List Nat :=
  ((t.cb c).bind CBInfo.host).toList ++
    (t.hostEv.filter fun h =>
      (t.signals.any fun g =>
        g.cb == c &&
        decide (0 < g.v) &&
        (t.encs.all fun p => p.2.cb != c || decide (p.2.n < g.n)) &&
        ((t.cb c).any fun ci => ci.commit.any (· < h.n) && hostEvSafe t c ci g.ev g.v h.n) &&
        g.ev == h.ev && decide (g.v ≤ h.v) && decide (g.n < h.n)) ||
      (t.qSignals.any fun g =>
        match t.cb c with
        | some ci => ci.q != 0 && ci.q == g.q && ci.commit.any (· < g.n) &&
            hostEvSafe t c ci g.ev g.v h.n &&
            g.ev == h.ev && decide (0 < g.v) && decide (g.v ≤ h.v) && decide (g.n < h.n)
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

/-- Merge sort of barriers by ascending event position `n`. -/
def sortBars (l : List Barrier) : List Barrier :=
  l.mergeSort fun a b => decide (a.n ≤ b.n)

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
(`a.enc ≠ b.enc`), taking precomputed `fr = m4FenceReach t a`. -/
def m4DirectWith (fr : List FenceEv) (a b : Op) : Bool :=
  a.enc != b.enc && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.after &&& a.stage) != 0 && (qb.before &&& b.stage) != 0 &&
      if !qb.isProducer then
        qb.enc == b.enc && decide (qb.n < b.n) && decide (PriorEnc t a.enc b.enc)
      else
        (qb.enc == a.enc && decide (a.n < qb.n) && decide (PriorEnc t a.enc b.enc)) ||
        (decide (PriorEnc t a.enc qb.enc) && decide (PriorEnc t qb.enc b.enc))) ||
    fr.any (fun u => t.fenceWait.any fun w =>
      m4FencePair t u w && (
        (w.enc == b.enc && w.coversWait b) ||
        (decide (PriorEnc t w.enc b.enc) && t.qBarriers.any fun qb =>
          qb.visOk && qb.isProducer && qb.enc == w.enc &&
          m4StageBridge t w.enc w.n (w.stages.getD stageCompute) qb.n qb.after &&
          (qb.before &&& b.stage) != 0))))

/-- Stage-exact, position-exact, visibility-aware direct Metal 4 ordering from `a` to `b`
(`a.enc ≠ b.enc`): consumer `q_barrier` in `b.enc` (`qb.n < b.n`), producer `q_barrier` in
`a.enc` (`a.n < qb.n`) or an intermediate encoder (`PriorEnc` on both sides), Metal 4 fence
chains (`u.coversUpd a` -> `w.coversWait b`), or a Metal 4 fence chain bridged to a producer
`q_barrier`. -/
def m4Direct (a b : Op) : Bool := m4DirectWith t (m4FenceReach t a) a b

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

/-- Operation `a` is ordered before encoder `em` (`a.enc ≠ em`), taking precomputed
`fr = m4FenceReach t a`. -/
def m4OutWith (fr : List FenceEv) (a : Op) (em : Nat) : Bool :=
  a.enc != em && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.after &&& a.stage) != 0 &&
      if !qb.isProducer then
        qb.enc == em && decide (PriorEnc t a.enc em) && m4CoversEncOut t em (some qb.n) qb.before
      else
        ((qb.enc == a.enc && decide (a.n < qb.n) && decide (PriorEnc t a.enc em)) ||
         (decide (PriorEnc t a.enc qb.enc) && decide (PriorEnc t qb.enc em))) &&
        m4CoversEncOut t em none qb.before) ||
    fr.any (fun u => t.fenceWait.any fun w =>
      w.enc == em && m4FencePair t u w &&
      match w.stages with
      | none => true
      | some ws => m4CoversEncOut t em (some w.n) ws))

/-- Operation `a` is ordered before encoder `em` (`a.enc ≠ em`) by a stage/position/visibility-exact
Metal 4 queue barrier or fence chain covering all work/outgoing edges of `em` (for chaining into
encoder-wide `GE` reachability). -/
def m4Out (a : Op) (em : Nat) : Bool := m4OutWith t (m4FenceReach t a) a em

/-- Operation `a` is ordered before `em`'s completion (`a.enc ≠ em`), taking precomputed
`fr = m4FenceReach t a`. -/
def m4OutHopWith (fr : List FenceEv) (a : Op) (em : Nat) : Bool :=
  a.enc != em && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.after &&& a.stage) != 0 &&
      if !qb.isProducer then
        qb.enc == em && decide (PriorEnc t a.enc em) && m4CoversEncHop t em (some qb.n) qb.before
      else
        ((qb.enc == a.enc && decide (a.n < qb.n) && decide (PriorEnc t a.enc em)) ||
         (decide (PriorEnc t a.enc qb.enc) && decide (PriorEnc t qb.enc em))) &&
        m4CoversEncHop t em none qb.before) ||
    fr.any (fun u => t.fenceWait.any fun w =>
      w.enc == em && m4FencePair t u w &&
      match w.stages with
      | none => true
      | some ws => m4CoversEncHop t em (some w.n) ws))

/-- Operation `a` is ordered before `em`'s completion (`a.enc ≠ em`) by a stage/position/visibility-exact
Metal 4 queue barrier or fence chain stalling at least one operation in `em` (for chaining into
command-buffer completion `HopR`). -/
def m4OutHop (a : Op) (em : Nat) : Bool := m4OutHopWith t (m4FenceReach t a) a em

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

end Verdict

/-- Whether recorded event signals are monotonic: no host `setSignaledValue:` lowers an event
below an earlier host or GPU signal, no later GPU signal lowers an event below an earlier host
signal, and no two GPU signals (`signals` or `qSignals`, including cross-queue or unknown queue)
decrease an event's value. -/
def eventsMonotonicB (t : Trace) : Bool :=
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

end AIRLean.CmdOrder
