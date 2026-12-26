/-!
# Ordering of GPU commands — runtime definitions (`AIRLean.CmdOrder`)
-/

namespace AIRLean.CmdOrder

/-! ## Relations -/

inductive Star {β : Type} (r : β → β → Prop) : β → β → Prop
  | refl (b : β) : Star r b b
  | tail {a b c : β} : Star r a b → r b c → Star r a c

inductive Plus {β : Type} (r : β → β → Prop) : β → β → Prop
  | single {a b : β} : r a b → Plus r a b
  | tail {a b c : β} : Plus r a b → r b c → Plus r a c

/-! ## Trace model (`AIRLean.Rec.Trace`, `Cmd.HazardCheck`) -/

structure CBInfo where
  q : Nat
  commit : Option Nat
  host : Option Nat
  complete : Option Nat
  enqueue : Option Nat
  mtl4 : Bool := false
  deriving DecidableEq

def CBInfo.queued (c : CBInfo) : Option Nat := match c.enqueue with | some k => some k | none => c.commit

structure EncInfo where
  cb : Nat
  n : Nat
  compute : Bool
  concurrent : Bool
  mtl4 : Bool := false
  deriving DecidableEq

def stageDispatch : Nat := 1 <<< 27
def stageBlit : Nat := 1 <<< 28
def stageML : Nat := 1 <<< 30
def stageCompute : Nat := stageDispatch ||| stageBlit
def visDevice : Nat := 1 ||| 2

structure Op where
  n : Nat
  enc : Nat
  cb : Nat
  bufs : List Nat
  stage : Nat := stageDispatch
  deriving DecidableEq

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

def Barrier.visOk (br : Barrier) : Bool := (br.vis &&& visDevice) != 0

structure FenceEv where
  n : Nat
  enc : Nat
  fence : Nat
  stages : Option Nat := none
  deriving DecidableEq

def FenceEv.coversUpd (u : FenceEv) (a : Op) : Bool :=
  match u.stages with | none => true | some s => decide (a.n < u.n) && (s &&& a.stage) != 0

def FenceEv.coversWait (w : FenceEv) (b : Op) : Bool :=
  match w.stages with | none => true | some s => decide (w.n < b.n) && (s &&& b.stage) != 0

structure EvCmd where
  n : Nat
  cb : Nat
  ev : Nat
  v : Nat
  deriving DecidableEq

structure HostEv where
  n : Nat
  ev : Nat
  v : Nat
  deriving DecidableEq

structure Mlx where
  enc : Nat
  upd : Bool
  fence : Option Nat
  v : Option Nat
  n : Option Nat := none
  deriving DecidableEq

structure IcbCall where
  enc : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq

structure QBarrier where
  enc : Nat
  cb : Nat
  n : Nat
  isProducer : Bool
  after : Nat
  before : Nat
  vis : Nat
  deriving DecidableEq

def QBarrier.visOk (qb : QBarrier) : Bool := (qb.vis &&& visDevice) != 0
def QBarrier.effective (qb : QBarrier) : Bool :=
  qb.visOk && (qb.after &&& stageCompute) != 0 && (qb.before &&& stageCompute) != 0

structure QEvCmd where
  n : Nat
  q : Nat
  ev : Nat
  v : Nat
  deriving DecidableEq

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

def Barrier.coversScope (t : Trace) (br : Barrier) (u : Nat) : Bool := if t.isTex u then br.textures else br.buffers
def Trace.cb (t : Trace) (c : Nat) : Option CBInfo := t.cbs.lookup c
def Trace.enc (t : Trace) (e : Nat) : Option EncInfo := t.encs.lookup e

def least : List Nat → Nat → Option Nat
  | [], _ => none
  | v :: l, w =>
    if w ≤ v then match least l w with | some u => some (min u v) | none => some v
    else least l w

section Checker
variable (t : Trace) (mw : Op → Nat → Bool)

def queuedOf (c : Nat) : Option Nat := (t.cb c).bind CBInfo.queued
def encQueued (e : Nat) : Option Nat := (t.enc e).bind fun i => queuedOf t i.cb

def sameQueueEnc (e1 e2 : Nat) : Bool :=
  match (t.enc e1).bind fun i => t.cb i.cb, (t.enc e2).bind fun i => t.cb i.cb with
  | some c1, some c2 => c1.q == 0 || c2.q == 0 || c1.q == c2.q
  | _, _ => true

def fenceOrder (u w : FenceEv) : Bool :=
  match t.enc u.enc, t.enc w.enc with
  | some i1, some i2 =>
    if i1.cb != i2.cb then
      match queuedOf t i1.cb, queuedOf t i2.cb with
      | some k1, some k2 => decide (k1 < k2) | _, _ => decide (u.n < w.n)
    else decide (u.n < w.n)
  | _, _ => decide (u.n < w.n)

def FenceE (e1 e2 : Nat) : Prop :=
  e1 ≠ e2 ∧ sameQueueEnc t e1 e2 = true ∧ ∃ u ∈ t.fenceUpd, ∃ w ∈ t.fenceWait,
    u.stages = none ∧ w.stages = none ∧ u.enc = e1 ∧ w.enc = e2 ∧ u.fence = w.fence ∧ fenceOrder t u w = true

def vals (ev : Nat) : List Nat :=
  (t.signals.filter (·.ev == ev)).map (·.v) ++
    (t.hostSig.filter (·.ev == ev)).map (·.v) ++ (t.qSignals.filter (·.ev == ev)).map (·.v)

def Releases (bv : Bool) (l : List Nat) (v w : Nat) : Prop :=
  (bv = true ∧ w ≤ v) ∨ (bv = false ∧ least l w = some v)

def EncBefore (e c n : Nat) : Prop := ∃ i ∈ (t.enc e).toList, i.cb = c ∧ i.n < n
def EncAfter (e c n : Nat) : Prop := ∃ i ∈ (t.enc e).toList, i.cb = c ∧ n < i.n

def EncBeforeQ (e q n : Nat) : Prop :=
  q ≠ 0 ∧ ∃ i ∈ (t.enc e).toList, ∃ c ∈ (t.cb i.cb).toList, c.q = q ∧ ∃ k ∈ c.commit.toList, k < n

def EncAfterQ (e q n : Nat) : Prop :=
  q ≠ 0 ∧ ∃ i ∈ (t.enc e).toList, ∃ c ∈ (t.cb i.cb).toList, c.q = q ∧ ∃ k ∈ c.commit.toList, n < k

def PriorEnc (e1 e2 : Nat) : Prop :=
  e1 ≠ e2 ∧ ∃ i1 ∈ (t.enc e1).toList, ∃ i2 ∈ (t.enc e2).toList,
    (i1.cb = i2.cb ∧ i1.n < i2.n) ∨
    (∃ c1 ∈ (t.cb i1.cb).toList, ∃ c2 ∈ (t.cb i2.cb).toList,
      c1.q ≠ 0 ∧ c1.q = c2.q ∧ ∃ k1 ∈ c1.queued.toList, ∃ k2 ∈ c2.queued.toList, k1 < k2)

instance decPriorEnc (e1 e2 : Nat) : Decidable (PriorEnc t e1 e2) := by unfold PriorEnc; infer_instance

def isMtl4 (o : Op) : Bool := (t.cb o.cb).any (·.mtl4) || (t.enc o.enc).any (·.mtl4)
def updVals (f : Option Nat) : List Nat := (t.mlx.filter fun m => m.upd && m.fence == f).filterMap (·.v)

def MlxE (bv : Bool) (e1 e2 : Nat) : Prop :=
  e1 ≠ e2 ∧ ∃ m1 ∈ t.mlx, ∃ m2 ∈ t.mlx, m1.upd = true ∧ m2.upd = false ∧ m1.fence = m2.fence ∧
    m1.enc = e1 ∧ m2.enc = e2 ∧ ∀ v ∈ m1.v.toList, ∀ w ∈ m2.v.toList, Releases bv (updVals t m2.fence) v w

def qpos (c : Nat) : Nat := (queuedOf t c).getD 0
def bnd : Nat := t.ops.foldr (fun o m => max (o.n + 1) m) 0
def tkey (o : Op) : Nat := qpos t o.cb * bnd t + o.n

def useQ (o : Op) (u : Nat) : List Nat :=
  match t.cb o.cb with
  | some c =>
    if u ∈ o.bufs ∧ t.untracked u = false ∧ c.mtl4 = false ∧ (t.enc o.enc).all (!·.mtl4) ∧
        c.q ≠ 0 ∧ c.commit.isSome then [c.q] else []
  | none => []

def TUse (o : Op) (u q : Nat) : Prop := o ∈ t.ops ∧ q ∈ useQ t o u

def LastW (u q : Nat) (w o : Op) : Prop :=
  TUse t w u q ∧ mw w u = true ∧ tkey t w < tkey t o ∧
    ∀ o' ∈ t.ops, TUse t o' u q → mw o' u = true → tkey t o' < tkey t o → tkey t o' ≤ tkey t w

def TrackedE (e1 e2 : Nat) : Prop :=
  e1 ≠ e2 ∧ ∃ o ∈ t.ops, o.enc = e2 ∧ ∃ u ∈ o.bufs, ∃ q ∈ useQ t o u,
    (∃ w ∈ t.ops, LastW t mw u q w o ∧ w.enc = e1) ∨
    (mw o u = true ∧ ∃ r ∈ t.ops, TUse t r u q ∧ mw r u = false ∧ tkey t r < tkey t o ∧
      r.enc = e1 ∧ ∀ o' ∈ t.ops, TUse t o' u q → mw o' u = true → tkey t o' < tkey t o → tkey t o' < tkey t r)

inductive Node where
  | enc (e : Nat) | ev (ev v : Nat) | step (s : Nat)
  deriving DecidableEq

def CommittedAt (e s : Nat) : Prop :=
  ∃ i ∈ (t.enc e).toList, ∃ c ∈ (t.cb i.cb).toList, c.commit = some s

def SigEnc (e ev v : Nat) : Prop :=
  (∃ g ∈ t.signals, g.ev = ev ∧ g.v = v ∧ EncBefore t e g.cb g.n) ∨
  (∃ g ∈ t.qSignals, g.ev = ev ∧ g.v = v ∧ EncBeforeQ t e g.q g.n)

def StepEv (s ev v : Nat) : Prop :=
  (∃ g ∈ t.signals, g.ev = ev ∧ g.v = v ∧ ∃ c ∈ (t.cb g.cb).toList, c.commit = some s) ∨
  (∃ h ∈ t.hostSig, h.n = s ∧ h.ev = ev ∧ h.v = v) ∨
  (∃ g ∈ t.qSignals, g.n = s ∧ g.ev = ev ∧ g.v = v)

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

def hostEvSafe (c : Nat) (ci : CBInfo) (ev v hn : Nat) : Bool :=
  t.hostSig.all (fun hs => !(hs.ev == ev && decide (v ≤ hs.v)) || decide (hn < hs.n)) &&
  t.qSignals.all (fun qs =>
    !(qs.ev == ev && decide (v ≤ qs.v)) || decide (hn < qs.n) ||
      (ci.q != 0 && qs.q == ci.q && ci.commit.any (· < qs.n))) &&
  t.signals.all (fun g' =>
    !(g'.ev == ev && (g'.cb != c && decide (v ≤ g'.v))) || decide (hn < g'.n) ||
      match t.cb g'.cb with
      | some c' =>
        c'.commit.any (hn < ·) ||
        (!ci.mtl4 && !c'.mtl4 && ci.q != 0 && c'.q == ci.q &&
          match ci.queued, c'.queued with | some k1, some k2 => decide (k1 < k2) | _, _ => false)
      | none => false)

def hostTimes (c : Nat) : List Nat :=
  ((t.cb c).bind CBInfo.host).toList ++
    (t.hostEv.filter fun h =>
      (t.signals.any fun g =>
        g.cb == c && decide (0 < g.v) &&
        (t.encs.all fun p => p.2.cb != c || decide (p.2.n < g.n)) &&
        ((t.cb c).any fun ci => ci.commit.any (· < h.n) && hostEvSafe t c ci g.ev g.v h.n) &&
        g.ev == h.ev && decide (g.v ≤ h.v) && decide (g.n < h.n)) ||
      (t.qSignals.any fun g =>
        match t.cb c with
        | some ci => ci.q != 0 && ci.q == g.q && ci.commit.any (· < g.n) &&
            hostEvSafe t c ci g.ev g.v h.n &&
            g.ev == h.ev && decide (0 < g.v) && decide (g.v ≤ h.v) && decide (g.n < h.n)
        | none => false)).map (·.n)

def doneTimes (c : Nat) : List Nat := ((t.cb c).bind CBInfo.complete).toList
def laxTimes (c : Nat) : List Nat := hostTimes t c ++ doneTimes t c
def stepTimes : List Nat := t.cbs.filterMap (·.2.commit) ++ t.hostSig.map (·.n) ++ t.qSignals.map (·.n)

def nodes : List Node :=
  t.encs.map (fun p => Node.enc p.1) ++ t.fenceUpd.map (fun u => Node.enc u.enc) ++
    t.fenceWait.map (fun w => Node.enc w.enc) ++ t.ops.map (fun o => Node.enc o.enc) ++
    t.mlx.map (fun m => Node.enc m.enc) ++ t.signals.map (fun g => Node.ev g.ev g.v) ++
    t.hostSig.map (fun h => Node.ev h.ev h.v) ++ t.qSignals.map (fun g => Node.ev g.ev g.v) ++
    (stepTimes t).map Node.step

variable (R : Node → Node → Prop)

def HopR (tm : Nat → List Nat) (x : Nat) (b : Op) : Prop :=
  ∃ ix ∈ (t.enc x).toList, ix.cb ≠ b.cb ∧ ∃ h ∈ tm ix.cb,
    (∃ c ∈ (t.cb b.cb).toList, ∃ k ∈ c.commit.toList, h < k) ∨
    ∃ s ∈ stepTimes t, h < s ∧ R (.step s) (.enc b.enc)

def ReachR (bv : Bool) (tm : Nat → List Nat) (a b : Op) : Prop :=
  (∃ z ∈ nodes t, GE t mw bv (.enc a.enc) z ∧ R z (.enc b.enc)) ∨
  ∃ x ∈ t.encs.map Prod.fst, R (.enc a.enc) (.enc x) ∧ HopR t R tm x b

def MayReachR (b a : Op) : Prop :=
  (∃ ib ∈ (t.enc b.enc).toList, ∃ p ∈ t.encs, ib.n ≤ p.2.n ∧ R (.enc p.1) (.enc a.enc)) ∨
  ∃ s ∈ stepTimes t, b.n < s ∧ R (.step s) (.enc a.enc)

def BarrierBetween (a b : Op) (u : Nat) : Prop :=
  ∃ br ∈ t.barriers, br.enc = a.enc ∧ a.n < br.n ∧ br.n < b.n ∧ br.m4 = false ∧
    (br.coversScope t u = true ∨ u ∈ br.res)

def sortBars (l : List Barrier) : List Barrier := l.mergeSort fun a b => decide (a.n ≤ b.n)

def m4StageStep (init : Nat) (reached : Nat) (br : Barrier) : Nat :=
  if ((init ||| reached) &&& br.after) != 0 then reached ||| br.before else reached

def m4BarsEnc (enc : Nat) : List Barrier :=
  sortBars (t.barriers.filter fun br => br.enc == enc && br.m4 && br.visOk)

def m4ReachStages (enc lo hi init : Nat) : Nat :=
  ((m4BarsEnc t enc).filter fun br => decide (lo < br.n) && decide (br.n < hi)).foldl (m4StageStep init) 0

def M4BarrierBetween (a b : Op) : Prop := (m4ReachStages t a.enc a.n b.n a.stage &&& b.stage) != 0
def InCall (a b : Op) : Prop := ∃ c ∈ t.calls, c.enc = a.enc ∧ c.lo ≤ a.n ∧ b.n ≤ c.hi

def IntraOrdered (a b : Op) (u : Nat) : Prop :=
  ∀ i ∈ (t.enc a.enc).toList, i.compute = false ∨ (i.concurrent = false ∧ ¬ InCall t a b) ∨
    BarrierBetween t a b u ∨ M4BarrierBetween t a b

def Shortcut (a b : Op) (u : Nat) : Prop :=
  t.untracked u = false ∧ isMtl4 t a = false ∧ isMtl4 t b = false ∧
    (a.cb = b.cb ∨ ∃ ca ∈ (t.cb a.cb).toList, ∃ cb ∈ (t.cb b.cb).toList, ca.q ≠ 0 ∧ ca.q = cb.q)

def hasM4Cross : Bool :=
  !t.qBarriers.isEmpty || t.fenceUpd.any (·.stages.isSome) || t.fenceWait.any (·.stages.isSome)

def m4FencePair (u w : FenceEv) : Bool :=
  (u.stages.isSome || w.stages.isSome) && u.enc != w.enc && sameQueueEnc t u.enc w.enc &&
    u.fence == w.fence && fenceOrder t u w

private def m4StageReach (enc : Nat) (keep : Nat → Bool) (st target : Nat) : Bool :=
  ((st ||| ((m4BarsEnc t enc).filter (keep ·.n)).foldl (m4StageStep st) 0) &&& target) != 0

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

def m4FenceReach (a : Op) : List FenceEv :=
  m4FenceClosureGo t t.fenceUpd.length (t.fenceUpd.filter fun u => u.enc == a.enc && u.coversUpd a &&
    (u.stages.isSome || t.fenceWait.any fun w => w.fence == u.fence && w.stages.isSome))

def m4DirectWith (fr : List FenceEv) (a b : Op) : Bool :=
  a.enc != b.enc && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.after &&& a.stage) != 0 && (qb.before &&& b.stage) != 0 &&
      if !qb.isProducer then qb.enc == b.enc && decide (qb.n < b.n) && decide (PriorEnc t a.enc b.enc)
      else (qb.enc == a.enc && decide (a.n < qb.n) && decide (PriorEnc t a.enc b.enc)) ||
           (decide (PriorEnc t a.enc qb.enc) && decide (PriorEnc t qb.enc b.enc))) ||
    fr.any (fun u => t.fenceWait.any fun w =>
      m4FencePair t u w && (
        (w.enc == b.enc && w.coversWait b) ||
        (decide (PriorEnc t w.enc b.enc) && t.qBarriers.any fun qb =>
          qb.visOk && qb.isProducer && qb.enc == w.enc &&
          m4StageBridge t w.enc w.n (w.stages.getD stageCompute) qb.n qb.after &&
          (qb.before &&& b.stage) != 0))))

def m4Direct (a b : Op) : Bool := m4DirectWith t (m4FenceReach t a) a b
def stageAllOps : Nat := stageCompute ||| stageML

private def m4CoversAt (em : Nat) (pos : Option Nat) (st : Nat) (out : Bool) (n target : Nat) : Bool :=
  match pos, out with
  | some p, true => m4StageBridge t em p st n target
  | some p, false => m4StageBridge t em n target p st
  | none, true => m4StageReach t em (fun x => decide (x < n)) st target
  | none, false => m4StageReach t em (fun x => decide (n < x)) target st

private def m4CoversEncCore (em : Nat) (pos : Option Nat) (st : Nat) (out : Bool) : Bool :=
  let emOps := t.ops.filter (·.enc == em)
  let emFences := (if out then t.fenceUpd else t.fenceWait).filter fun f => f.enc == em && f.stages.isNone
  let opsOk := if emOps.isEmpty then (st &&& stageAllOps) != 0
    else emOps.all fun o => m4CoversAt t em pos st out o.n o.stage
  let fencesOk := match pos with
    | some p => emFences.all fun f => if out then decide (p < f.n) else decide (f.n < p)
    | none => true
  let mlxOk := (t.mlx.filter (·.enc == em)).all fun m => match pos, m.n with
    | some _, none => false
    | none, none => (st &&& stageDispatch) != 0
    | _, some mn => m4CoversAt t em pos st out mn stageDispatch
  opsOk && fencesOk && mlxOk

def m4CoversOpOut (em : Nat) (pos : Option Nat) (st : Nat) (o : Op) : Bool := m4CoversAt t em pos st true o.n o.stage
def m4CoversEncOut (em : Nat) (pos : Option Nat) (st : Nat) : Bool := m4CoversEncCore t em pos st true
def m4CoversEncHop (em : Nat) (pos : Option Nat) (st : Nat) : Bool :=
  let emOps := t.ops.filter (·.enc == em)
  if emOps.isEmpty then (st &&& stageAllOps) != 0 else emOps.any (m4CoversOpOut t em pos st)
def m4CoversEncIn (em : Nat) (pos : Option Nat) (st : Nat) : Bool := m4CoversEncCore t em pos st false

private def m4OutWithCore (covers : Nat → Option Nat → Nat → Bool) (fr : List FenceEv) (a : Op) (em : Nat) : Bool :=
  a.enc != em && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.after &&& a.stage) != 0 &&
      if !qb.isProducer then qb.enc == em && decide (PriorEnc t a.enc em) && covers em (some qb.n) qb.before
      else ((qb.enc == a.enc && decide (a.n < qb.n) && decide (PriorEnc t a.enc em)) ||
            (decide (PriorEnc t a.enc qb.enc) && decide (PriorEnc t qb.enc em))) && covers em none qb.before) ||
    fr.any (fun u => t.fenceWait.any fun w =>
      w.enc == em && m4FencePair t u w && match w.stages with | none => true | some ws => covers em (some w.n) ws))

def m4OutWith (fr : List FenceEv) (a : Op) (em : Nat) : Bool := m4OutWithCore t (m4CoversEncOut t) fr a em
def m4Out (a : Op) (em : Nat) : Bool := m4OutWith t (m4FenceReach t a) a em
def m4OutHopWith (fr : List FenceEv) (a : Op) (em : Nat) : Bool := m4OutWithCore t (m4CoversEncHop t) fr a em
def m4OutHop (a : Op) (em : Nat) : Bool := m4OutHopWith t (m4FenceReach t a) a em

def m4In (em : Nat) (b : Op) : Bool :=
  em != b.enc && (
    t.qBarriers.any (fun qb =>
      qb.visOk && (qb.before &&& b.stage) != 0 &&
      if !qb.isProducer then
        qb.enc == b.enc && decide (qb.n < b.n) && decide (PriorEnc t em b.enc) && m4CoversEncIn t em none qb.after
      else
        (qb.enc == em && decide (PriorEnc t em b.enc) && m4CoversEncIn t em (some qb.n) qb.after) ||
        (decide (PriorEnc t em qb.enc) && decide (PriorEnc t qb.enc b.enc) && m4CoversEncIn t em none qb.after)) ||
    t.fenceUpd.any (fun u => u.enc == em &&
      (match u.stages with | none => true | some us => m4CoversEncIn t em (some u.n) us) &&
      t.fenceWait.any fun w => w.enc == b.enc && m4FencePair t u w && w.coversWait b))

def M4Ord (R : Node → Node → Prop) (bv : Bool) (tm : Nat → List Nat) (a b : Op) : Prop :=
  hasM4Cross t = true ∧ a.enc ≠ b.enc ∧ (
    m4Direct t a b = true ∨
    (∃ em ∈ t.encs.map Prod.fst, em ≠ b.enc ∧
      ((m4Out t a em = true ∧ R (.enc em) (.enc b.enc)) ∨ (m4OutHop t a em = true ∧ HopR t R tm em b))) ∨
    (∃ em ∈ t.encs.map Prod.fst, em ≠ a.enc ∧
      (∃ z ∈ nodes t, GE t mw bv (.enc a.enc) z ∧ R z (.enc em)) ∧ m4In t em b = true))

end Checker

/-! ## Decidability -/

section Dec
variable (t : Trace) (mw : Op → Nat → Bool)

instance decFenceE (e1 e2 : Nat) : Decidable (FenceE t e1 e2) := by unfold FenceE; infer_instance
instance decReleases (bv : Bool) (l : List Nat) (v w : Nat) : Decidable (Releases bv l v w) := by unfold Releases; infer_instance
instance decEncBefore (e c n : Nat) : Decidable (EncBefore t e c n) := by unfold EncBefore; infer_instance
instance decEncAfter (e c n : Nat) : Decidable (EncAfter t e c n) := by unfold EncAfter; infer_instance
instance decEncBeforeQ (e q n : Nat) : Decidable (EncBeforeQ t e q n) := by unfold EncBeforeQ; infer_instance
instance decEncAfterQ (e q n : Nat) : Decidable (EncAfterQ t e q n) := by unfold EncAfterQ; infer_instance
instance decSigEnc (e ev v : Nat) : Decidable (SigEnc t e ev v) := by unfold SigEnc; infer_instance
instance decStepEv (s ev v : Nat) : Decidable (StepEv t s ev v) := by unfold StepEv; infer_instance
instance decMlxE (bv : Bool) (e1 e2 : Nat) : Decidable (MlxE t bv e1 e2) := by unfold MlxE; infer_instance
instance decTUse (o : Op) (u q : Nat) : Decidable (TUse t o u q) := by unfold TUse; infer_instance
instance decLastW (u q : Nat) (w o : Op) : Decidable (LastW t mw u q w o) := by unfold LastW; infer_instance
instance decTrackedE (e1 e2 : Nat) : Decidable (TrackedE t mw e1 e2) := by unfold TrackedE; infer_instance
instance decCommittedAt (e s : Nat) : Decidable (CommittedAt t e s) := by unfold CommittedAt; infer_instance
instance decGE (bv : Bool) : DecidableRel (GE t mw bv) := fun x y => by cases x <;> cases y <;> unfold GE <;> infer_instance

variable (R : Node → Node → Prop) [DecidableRel R]

instance decHopR (tm : Nat → List Nat) (x : Nat) (b : Op) : Decidable (HopR t R tm x b) := by unfold HopR; infer_instance
instance decReachR (bv : Bool) (tm : Nat → List Nat) (a b : Op) : Decidable (ReachR t mw R bv tm a b) := by unfold ReachR; infer_instance
instance decMayReachR (b a : Op) : Decidable (MayReachR t R b a) := by unfold MayReachR; infer_instance
instance decInCall (a b : Op) : Decidable (InCall t a b) := by unfold InCall; infer_instance
instance decM4BarrierBetween (a b : Op) : Decidable (M4BarrierBetween t a b) := by unfold M4BarrierBetween; infer_instance
instance decIntraOrdered (a b : Op) (u : Nat) : Decidable (IntraOrdered t a b u) := by unfold IntraOrdered BarrierBetween M4BarrierBetween InCall; infer_instance
instance decShortcut (a b : Op) (u : Nat) : Decidable (Shortcut t a b u) := by unfold Shortcut; infer_instance
instance decM4Ord (bv : Bool) (tm : Nat → List Nat) (a b : Op) : Decidable (M4Ord t mw R bv tm a b) := by unfold M4Ord; infer_instance

end Dec

/-! ## The verdict on a pair -/

inductive Verdict where
  | ordered | serialized | unordered
  deriving DecidableEq, Repr

section Verdict
variable (t : Trace) (mw : Op → Nat → Bool) (Rt Rf : Node → Node → Prop)

def FwdOrd (a b : Op) (u : Nat) : Prop :=
  (a.enc = b.enc ∧ IntraOrdered t a b u) ∨
  (a.enc ≠ b.enc ∧ (Shortcut t a b u ∨ ReachR t mw Rt true (hostTimes t) a b ∨ M4Ord t mw Rt true (hostTimes t) a b))

def FwdWeak (a b : Op) (u : Nat) : Prop :=
  a.enc ≠ b.enc ∧ ¬ Shortcut t a b u ∧ (ReachR t mw Rt true (laxTimes t) a b ∨ M4Ord t mw Rt true (laxTimes t) a b)

def RevOrd (a b : Op) : Prop :=
  (MayReachR t Rf b a ∧ ReachR t mw Rf false (hostTimes t) b a) ∨ M4Ord t mw Rf false (hostTimes t) b a

def RevWeak (a b : Op) : Prop :=
  (MayReachR t Rf b a ∧ ReachR t mw Rf false (laxTimes t) b a) ∨ M4Ord t mw Rf false (laxTimes t) b a

instance decFwdOrd [DecidableRel Rt] (a b : Op) (u : Nat) : Decidable (FwdOrd t mw Rt a b u) := by unfold FwdOrd; infer_instance
instance decFwdWeak [DecidableRel Rt] (a b : Op) (u : Nat) : Decidable (FwdWeak t mw Rt a b u) := by unfold FwdWeak; infer_instance
instance decRevOrd [DecidableRel Rf] (a b : Op) : Decidable (RevOrd t mw Rf a b) := by unfold RevOrd; infer_instance
instance decRevWeak [DecidableRel Rf] (a b : Op) : Decidable (RevWeak t mw Rf a b) := by unfold RevWeak; infer_instance

def verdictR [DecidableRel Rt] [DecidableRel Rf] (a b : Op) (u : Nat) : Verdict :=
  if FwdOrd t mw Rt a b u ∨ RevOrd t mw Rf a b then .ordered
  else if FwdWeak t mw Rt a b u ∨ RevWeak t mw Rf a b then .serialized else .unordered

end Verdict

def eventsMonotonicB (t : Trace) : Bool :=
  let leOrd (n1 v1 n2 v2 : Nat) := !(n1 < n2) || decide (v1 ≤ v2)
  let hostOk := t.hostSig.all fun h2 =>
    t.hostSig.all (fun h1 => h1.ev != h2.ev || leOrd h1.n h1.v h2.n h2.v) &&
    t.signals.all (fun g => g.ev != h2.ev || leOrd g.n g.v h2.n h2.v) &&
    t.qSignals.all (fun g => g.ev != h2.ev || leOrd g.n g.v h2.n h2.v)
  let afterHostOk := t.hostSig.all fun h1 =>
    t.signals.all (fun g =>
      !(h1.ev == g.ev && (h1.n < g.n || ((t.cb g.cb).any fun c => c.commit.any (h1.n < ·)))) ||
        decide (h1.v ≤ g.v)) &&
    t.qSignals.all (fun g => h1.ev != g.ev || leOrd h1.n h1.v g.n g.v)
  let qSigOk := t.qSignals.all fun g2 => t.qSignals.all fun g1 => g1.ev != g2.ev || leOrd g1.n g1.v g2.n g2.v
  let cbSigOk := t.signals.all fun g2 => t.signals.all fun g1 =>
    if g1.ev != g2.ev then true else
      let (t1, t2) :=
        if g1.cb == g2.cb then (g1.n, g2.n)
        else match t.cb g1.cb, t.cb g2.cb with
          | some c1, some c2 =>
            if c1.q != 0 && c1.q == c2.q then
              match c1.queued, c2.queued with | some k1, some k2 => (k1, k2) | _, _ => (g1.n, g2.n)
            else (g1.n, g2.n)
          | _, _ => (g1.n, g2.n)
      leOrd t1 g1.v t2 g2.v
  let crossSigOk := t.signals.all fun g1 => t.qSignals.all fun g2 =>
    if g1.ev != g2.ev then true else
      let t1 := match t.cb g1.cb with
        | some c1 => if c1.q != 0 && c1.q == g2.q then c1.commit.getD g1.n else g1.n
        | none => g1.n
      leOrd t1 g1.v g2.n g2.v && leOrd g2.n g2.v t1 g1.v
  hostOk && afterHostOk && qSigOk && cbSigOk && crossSigOk

end AIRLean.CmdOrder
