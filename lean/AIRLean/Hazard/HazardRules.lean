import AIRLean.Hazard.CmdOrderFastDefs

/-!
# The inter-dispatch verdict rules

Inter-dispatch finding tiers (`raceTier`, `Launch.threadsTier`, `Launch.tgTier`, `gpuErrorTier`,
`hostTier`, `unwrittenTier`) evaluated natively by `Cmd.HazardCheck` and `Cmd.HazardExtCmd`.
Soundness theorems live in `AIRLean.Hazard.HazardRulesProofs`.
-/

namespace AIRLean.HazardRules
open AIRLean.CmdOrder

/-- A finding's tier (`none`: no finding). -/
inductive Tier where
  | none | suspect | definite | confirmed
  deriving DecidableEq, Repr

/-! ## dispatch-race -/

/-- `Order.relation`, refined with partial barriers and tracked buffers across queues. -/
inductive Rel where
  | concurrent | partialBarrier | crossEncoder | crossEncoderMtl4 | crossCB | crossQueue | crossQueueTracked | icbCall
  deriving DecidableEq, Repr

/-- Read after write, write after read, write after write (`a` encoded before `b`). -/
inductive Dir where
  | raw | war | waw
  deriving DecidableEq, Repr

/-- Unordered relations MEASURED to overlap on Apple silicon (`lean/profiles/`, `docs/apple-gpu.md` 6). -/
def measured : Rel → Dir → Bool
  | .concurrent, _ => true
  | .icbCall, _ => true
  | .crossEncoderMtl4, _ => true
  | .crossCB, _ => true
  | .crossQueue, _ => true
  | _, _ => false

/-- One byte of the buffer as the two access sets show it: read/write/atomic states (`0/1/2`),
complete flags (`ac`/`bc`), final values `(faD, faS)`/`(fbD, fbS)`, and inputs `(aiD, aiV)`/`(biD, biV)`. -/
structure Byte where
  ar : Nat
  aw : Nat
  ax : Nat
  br : Nat
  bw : Nat
  bx : Nat
  ac : Bool
  bc : Bool
  faD : Nat
  faS : Nat
  fbD : Nat
  fbS : Nat
  aiD : Nat
  aiV : Nat
  biD : Nat
  biV : Nat
  deriving Repr

namespace Byte
variable (x : Byte)

/-- An exact conflict: one side writes (or RMWs) the byte exactly and the other accesses it exactly. -/
def hit : Bool :=
  (x.aw == 1 && (x.br == 1 || x.bw == 1 || x.bx == 1)) || (x.ar == 1 && (x.bw == 1 || x.bx == 1)) ||
    (x.ax == 1 && (x.bw == 1 || x.br == 1))

def writes : Bool := x.aw != 0 || x.bw != 0

/-- Direction: both write (WAW), only `a` writes (RAW), only `b` (WAR). -/
def dir : Dir := if x.aw != 0 && x.bw != 0 then .waw else if x.aw != 0 then .raw else .war

/-- No write at an unknown address; each written value exact from a complete run; prior byte known. -/
def known : Bool :=
  x.aw != 2 && x.bw != 2 && (x.aw == 0 || (x.ac && x.faS == 1)) && (x.bw == 0 || (x.bc && x.fbS == 1)) &&
    (!(x.aw != 0 && x.bw == 0) || x.aiV == 1) && (!(x.bw != 0 && x.aw == 0) || x.biV == 1)

/-- Value shown in direction `d` in program order (`true`) or reversed (`false`). -/
def seen : Dir → Bool → Nat
  | .raw, true => x.faD | .raw, false => x.aiD
  | .war, true => x.biD | .war, false => x.fbD
  | .waw, true => x.fbD | .waw, false => x.faD

/-- Direction this byte backs a DEFINITE in: exact conflict with known differing values. -/
def backs : Option Dir :=
  if x.hit && x.writes && x.known && x.seen x.dir true != x.seen x.dir false then some x.dir else none

end Byte

section Race
variable (t : Trace)

/-- Relation for an unordered pair (with partial barrier and ICB-call refinements). -/
def relation (a b : Op) (u : Nat) : Rel :=
  if a.enc = b.enc then
    if ∃ br ∈ t.barriers, br.enc = a.enc ∧ a.n < br.n ∧ br.n < b.n then .partialBarrier
    else if (t.enc a.enc).any (!·.concurrent) && decide (InCall t a b) then .icbCall
    else .concurrent
  else if a.cb = b.cb then
    if isMtl4 t a && isMtl4 t b then .crossEncoderMtl4 else .crossEncoder
  else if ∃ ca ∈ (t.cb a.cb).toList, ∃ cb ∈ (t.cb b.cb).toList, ca.q ≠ 0 ∧ ca.q = cb.q then .crossCB
  else if t.untracked u = true || (isMtl4 t a && isMtl4 t b) then .crossQueue
  else .crossQueueTracked

/-- Extra trace context: blits, ICB commands, Metal 4 presence, guard EFAULT, opaque passes. -/
structure Ctx where
  blits : List Nat
  icb : List Nat
  mtl4 : Bool
  efault : Bool
  opaquePass : Bool := false

/-- An indirect command buffer command encoded after the earlier ordinary dispatch in one encoder. -/
def icbAfterDirect (cx : Ctx) (a b : Op) : Bool :=
  let (x, y) := if a.n ≤ b.n then (a, b) else (b, a)
  !cx.icb.contains x.n &&
    cx.icb.any fun n => x.n < n && n ≤ y.n && t.ops.any fun o => o.n == n && o.enc == x.enc

/-- A Metal 4 queue barrier on `x.enc`, between `x.enc` and `y.enc`, or on `y.enc` that did not order them. -/
def partialMtl4QBarrier (a b : Op) : Bool :=
  let (x, y) := if a.n ≤ b.n then (a, b) else (b, a)
  t.qBarriers.any fun qb =>
    (qb.isProducer &&
      (qb.enc == x.enc || (decide (PriorEnc t x.enc qb.enc) && decide (PriorEnc t qb.enc y.enc)))) ||
    (!qb.isProducer && qb.enc == y.enc)

/-- A Metal 4 stage-annotated fence on `x.enc` (update) or `y.enc` (wait) that did not order them. -/
def partialMtl4Fence (a b : Op) : Bool :=
  let (x, y) := if a.n ≤ b.n then (a, b) else (b, a)
  t.fenceUpd.any (fun u => u.stages.isSome && u.enc == x.enc) ||
  t.fenceWait.any (fun w => w.stages.isSome && w.enc == y.enc)

/-- `o`'s command buffer is known, with a known queue. -/
def knownQueue (o : Op) : Bool := match t.cb o.cb with | some c => c.q != 0 | none => false

/-- The blit of the pair is queued before the other op, or a queue position is unknown. -/
def blitFirst (cx : Ctx) (a b : Op) : Bool :=
  let (bl, ot) := if cx.blits.contains a.n then (a, b) else (b, a)
  match queuedOf t bl.cb, queuedOf t ot.cb with
  | some qb, some qo => decide (qb < qo)
  | _, _ => true

/-- Metal 4 unmeasured guard: mixed Metal 3/4, Metal 4 blits/ICBs, or partial queue barrier/fence. -/
def mtl4Unmeasured (cx : Ctx) (a b : Op) (r : Rel) : Bool :=
  let cross := r == .crossCB || r == .crossQueue
  let m4a := isMtl4 t a
  let m4b := isMtl4 t b
  let bothM4 := m4a && m4b
  let anyM4 := m4a || m4b
  (cross && cx.mtl4 && !bothM4) || (m4a != m4b) ||
    (anyM4 && (cx.blits.contains a.n || cx.blits.contains b.n ||
      cx.icb.contains a.n || cx.icb.contains b.n)) ||
    (bothM4 && (partialMtl4QBarrier t a b || partialMtl4Fence t a b))

/-- Measured relations kept SUSPECT (unmeasured overlap or unrecorded sync). -/
def unmeasured (cx : Ctx) (a b : Op) (r : Rel) : Bool :=
  let crossM4 := r == .crossCB || r == .crossQueue || r == .crossEncoderMtl4
  let ba := cx.blits.contains a.n
  let bb := cx.blits.contains b.n
  (crossM4 && !t.mlx.isEmpty) || mtl4Unmeasured t cx a b r || (crossM4 && cx.opaquePass) ||
    (r == .crossQueue && !(knownQueue t a && knownQueue t b)) ||
    (ba && bb) || (r == .crossCB && ba != bb && blitFirst t cx a b) ||
    (r == .concurrent && icbAfterDirect t cx a b)

/-- Verdict, relation and tier of pair `(a, b)` on buffer `u` with witness bytes `ws`. -/
def raceTier (ix : Index) (gt gf : Graph) (cx : Ctx) (ws : List Byte) (a b : Op) (u : Nat) :
    Except String (Verdict × Rel × Tier) := do
  let v ← verdictFast t ix gt gf a b u
  let r := relation t a b u
  let ok := ws.any fun x => match x.backs with | some d => measured r d | none => false
  return (v, r, if v == .ordered then .none
    else if v == .unordered && ok && !unmeasured t cx a b r && gf.acyclic && ix.eventsMonotonic
    then .definite else .suspect)

end Race

/-! ## launch-limit -/

/-- Hardware/API ceilings (`lean/profiles/`, `docs/apple-gpu.md` 6). -/
def maxThreads : Nat := 1024
def tgApi : Nat := 32768
def tgWorks : Nat := 65536

/-- Recorded launch parameters for threadgroup thread/memory checks. -/
structure Launch where
  tpt : List Nat
  maxTotal : Nat
  grid : Bool
  static : Nat
  dynamic : Option Nat
  tgLimit : Nat := tgWorks

namespace Launch
variable (l : Launch)

def threads : Nat := (l.tpt.getD 0 1) * (l.tpt.getD 1 1) * (l.tpt.getD 2 1)
def limit : Nat := if l.maxTotal = 0 then maxThreads else min l.maxTotal maxThreads
def threadsTier : Tier := if l.grid && decide (l.limit < l.threads) then .definite else .none

def tgTier : Tier :=
  match l.dynamic with
  | some d => if l.tgLimit < l.static + d then .definite else if tgApi < l.static + d then .suspect else .none
  | none => .none

end Launch

/-! ## gpu-error -/

/-- `MTLCommandBufferError` codes the program itself causes (page fault, invalid resource, memoryless, stack overflow). -/
def programCodes : List Nat := [3, 9, 10, 12]

structure CbError where
  cb : Nat
  code : Option Nat
  domainOk : Bool

section GpuError
variable (t : Trace)

/-- When the failure was seen (completion handler or host wait). -/
def failAt (c : Nat) : Option Nat :=
  (t.cb c).bind fun ci => (ci.complete.toList ++ ci.host.toList).min?

/-- Work encoded after failure in another command buffer binding a buffer of the failed CB. -/
def LaterUse (c : Nat) : Prop :=
  ∃ k ∈ (failAt t c).toList, ∃ o ∈ t.ops, k < o.n ∧ o.cb ≠ c ∧
    ∃ o' ∈ t.ops, o'.cb = c ∧ ∃ x ∈ o.bufs, x ∈ o'.bufs

instance (c : Nat) : Decidable (LaterUse t c) := by unfold LaterUse; infer_instance

def gpuErrorTier (e : CbError) : Tier :=
  if decide (LaterUse t e.cb) && e.domainOk && e.code.any programCodes.contains
  then .confirmed else .suspect

end GpuError

/-! ## host-race (preview) -/

/-- Guard-mode host access trap against one GPU operation. -/
structure Trap where
  n : Nat
  op : Op
  cb : Nat
  status : Option Nat
  write : Bool
  dispatch : Bool
  hit : Nat
  exactSet : Bool
  complete : Bool
  finD : Nat
  finS : Nat
  inD : Nat
  inV : Nat
  hostSync : Bool

section Host
variable (t : Trace)

/-- Command buffer (or a later one on the same queue) completed or was waited for before `n`. -/
def DoneBefore (c n : Nat) : Prop :=
  ∃ ci ∈ (t.cb c).toList, ∃ p ∈ t.cbs,
    (p.1 = c ∨ (ci.q ≠ 0 ∧ p.2.q = ci.q ∧
      ∃ k ∈ (queuedOf t p.1).toList, ∃ k0 ∈ (queuedOf t c).toList, k0 < k)) ∧
    ((∃ x ∈ p.2.complete.toList, x < n) ∨ ∃ x ∈ p.2.host.toList, x < n)

def HostObservedEv (cm : Nat) (g : EvCmd) (n : Nat) : Prop :=
  0 < g.v ∧ ∃ h ∈ t.hostEv, cm < h.n ∧ g.n < h.n ∧ h.n < n ∧ h.ev = g.ev ∧ g.v ≤ h.v

instance (cm : Nat) (g : EvCmd) (n : Nat) : Decidable (HostObservedEv t cm g n) := by
  unfold HostObservedEv; infer_instance

def SeenByHostLater (o : Op) (n : Nat) : Prop :=
  ∃ ci ∈ (t.cb o.cb).toList, ci.mtl4 = false ∧ ci.q ≠ 0 ∧ ∃ k0 ∈ (queuedOf t o.cb).toList,
    ∃ g ∈ t.signals, g.cb ≠ o.cb ∧
      ∃ cg ∈ (t.cb g.cb).toList, cg.mtl4 = false ∧ cg.q = ci.q ∧
        ∃ kg ∈ (queuedOf t g.cb).toList, k0 < kg ∧
        ∃ cm ∈ cg.commit.toList, HostObservedEv t cm g n

instance (o : Op) (n : Nat) : Decidable (SeenByHostLater t o n) := by
  unfold SeenByHostLater; infer_instance

/-- Host observed an event value signalled after `o` and its commit before `n`. -/
def SeenByHost (o : Op) (n : Nat) : Prop :=
  (∃ ci ∈ (t.cb o.cb).toList, ∃ k ∈ ci.commit.toList,
    ∃ g ∈ t.signals, g.cb = o.cb ∧ o.n < g.n ∧ HostObservedEv t k g n) ∨
  SeenByHostLater t o n ∨
  (∃ ci ∈ (t.cb o.cb).toList, ci.q ≠ 0 ∧ ∃ k ∈ ci.commit.toList,
    ∃ g ∈ t.qSignals, g.q = ci.q ∧ k < g.n ∧ 0 < g.v ∧
      ∃ h ∈ t.hostEv, g.n < h.n ∧ h.n < n ∧ h.ev = g.ev ∧ g.v ≤ h.v)

/-- Event signal/wait on `c`, ahead of `c`, behind `c`, or via Metal 4 queue signals/waits. -/
def EventSync (c : Nat) : Prop :=
  (∃ g ∈ t.signals, g.cb = c) ∨ (∃ w ∈ t.waits, w.cb = c) ∨
    (∃ w ∈ t.waits, w.cb ≠ c ∧ ∃ kx ∈ (queuedOf t w.cb).toList, ∃ k ∈ (queuedOf t c).toList, kx < k ∧
      ∀ cx ∈ (t.cb w.cb).toList, ∀ ci ∈ (t.cb c).toList, cx.q = 0 ∨ ci.q = 0 ∨ cx.q = ci.q) ∨
    (∃ g ∈ t.signals, g.cb ≠ c ∧ ∃ k ∈ (queuedOf t c).toList, ∃ kg ∈ (queuedOf t g.cb).toList, k < kg ∧
      ∀ cg ∈ (t.cb g.cb).toList, ∀ ci ∈ (t.cb c).toList, cg.q = 0 ∨ ci.q = 0 ∨ cg.q = ci.q) ∨
    ((∃ g ∈ t.qSignals, ∀ ci ∈ (t.cb c).toList, ci.q = 0 ∨ g.q = 0 ∨ g.q = ci.q) ∨
     (∃ w ∈ t.qWaits, ∀ ci ∈ (t.cb c).toList, ci.q = 0 ∨ w.q = 0 ∨ w.q = ci.q))

def CommittedBefore (c n : Nat) : Prop := ∃ ci ∈ (t.cb c).toList, ∃ k ∈ ci.commit.toList, k ≤ n

instance (c n : Nat) : Decidable (DoneBefore t c n) := by unfold DoneBefore; infer_instance
instance (o : Op) (n : Nat) : Decidable (SeenByHost t o n) := by unfold SeenByHost; infer_instance
instance (c : Nat) : Decidable (EventSync t c) := by unfold EventSync; infer_instance
instance (c n : Nat) : Decidable (CommittedBefore t c n) := by unfold CommittedBefore; infer_instance

def Racing (x : Trap) : Prop :=
  CommittedBefore t x.cb x.n ∧ ¬ DoneBefore t x.cb x.n ∧ ¬ SeenByHost t x.op x.n ∧
    (x.status = some 2 ∨ x.status = some 3)

def Exact (x : Trap) : Prop :=
  x.write = false ∧ x.dispatch = true ∧ x.hit = 1 ∧ x.complete = true ∧ x.finS = 1 ∧ x.inV = 1 ∧
    x.inD ≠ x.finD ∧ x.hostSync = false

instance (x : Trap) : Decidable (Racing t x) := by unfold Racing; infer_instance
instance (x : Trap) : Decidable (Exact x) := by unfold Exact; infer_instance

def hostTier (cx : Ctx) (x : Trap) : Tier :=
  if ¬ CommittedBefore t x.cb x.n ∨ DoneBefore t x.cb x.n ∨ SeenByHost t x.op x.n ∨
      (∃ s ∈ x.status.toList, 4 ≤ s) ∨ (x.hit = 0 ∧ x.exactSet = true) then .none
  else if Racing t x ∧ Exact x ∧ ¬ EventSync t x.cb ∧ t.mlx = [] ∧ cx.efault = false then .definite
  else .suspect

end Host

/-! ## unwritten-read (preview) -/

structure Unwritten where
  hold : Bool
  sees : Option Bool
  generated : Bool
  saturated : Bool
  readerWrites : Bool
  clean : Bool

def unwrittenTier (x : Unwritten) : Tier :=
  if x.hold && x.sees == some true && !x.generated && !x.saturated && !x.readerWrites && x.clean
  then .definite else .suspect

end AIRLean.HazardRules
