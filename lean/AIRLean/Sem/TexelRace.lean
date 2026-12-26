/-! Texel-Exact Access Sets & Ping-Pong `MTLTexture` Race Verifier (`AIRLean.Sem.TexelRace`). -/

namespace AIRLean.Sem.TexelRace

structure TexelLoc where
  texId : Nat
  mip : Nat := 0
  slice : Nat := 0
  x : Nat := 0
  y : Nat := 0
  z : Nat := 0
  deriving Repr, DecidableEq, Inhabited

inductive TexAccessKind where
  | read | write | readWrite
  deriving Repr, DecidableEq, BEq

def TexAccessKind.isWrite (k : TexAccessKind) : Bool := k != .read
def TexAccessKind.isRead (k : TexAccessKind) : Bool := k != .write

inductive TexBarrierScope where
  | none | buffersOnly | textures | all
  deriving Repr, DecidableEq, BEq

def TexBarrierScope.coversTextures (s : TexBarrierScope) : Bool := s == .textures || s == .all

structure TexelEvent where
  pos : Nat
  passId : Nat
  threadId : Nat
  loc : TexelLoc
  kind : TexAccessKind
  exact : Bool := true
  deriving Repr, DecidableEq, BEq

structure TexBarrierEv where
  pos : Nat
  passId : Nat
  scope : TexBarrierScope
  texIds : List Nat := []
  deriving Repr, DecidableEq, BEq

structure PassEdge where
  srcPass : Nat
  dstPass : Nat
  deriving Repr, DecidableEq, BEq

structure TexelTrace where
  events : List TexelEvent
  barriers : List TexBarrierEv := []
  passEdges : List PassEdge := []
  deriving Repr, DecidableEq

inductive TexHazardKind where
  | raw | war | waw
  deriving Repr, DecidableEq, BEq

structure TexelRaceFinding where
  pos1 : Nat
  pos2 : Nat
  pass1 : Nat
  pass2 : Nat
  loc : TexelLoc
  hazard : TexHazardKind
  deriving Repr, DecidableEq, BEq

def barrierOrders (b : TexBarrierEv) (e1 e2 : TexelEvent) : Bool :=
  b.passId == e1.passId && e1.passId == e2.passId && decide (e1.pos < b.pos) &&
  decide (b.pos < e2.pos) && (b.scope.coversTextures || b.texIds.contains e1.loc.texId)

def passReachableGo (edges : List PassEdge) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, frontier, dst =>
    if frontier.contains dst then true
    else
      let next := edges.filterMap fun ed =>
        if frontier.contains ed.srcPass && !frontier.contains ed.dstPass then some ed.dstPass else none
      if next.isEmpty then false else passReachableGo edges fuel (frontier ++ next) dst

def passOrdered (edges : List PassEdge) (src dst : Nat) : Bool :=
  src != dst && passReachableGo edges (edges.length + 1) [src] dst

def eventsOrdered (tr : TexelTrace) (e1 e2 : TexelEvent) : Bool :=
  if e1.passId == e2.passId then
    e1.threadId == e2.threadId || tr.barriers.any fun b => barrierOrders b e1 e2 || barrierOrders b e2 e1
  else passOrdered tr.passEdges e1.passId e2.passId || passOrdered tr.passEdges e2.passId e1.passId

def classifyHazard (k1 k2 : TexAccessKind) : Option TexHazardKind :=
  if k1.isWrite && k2.isWrite then some .waw
  else if k1.isWrite && k2.isRead then some .raw
  else if k1.isRead && k2.isWrite then some .war
  else none

def isHazardPair (tr : TexelTrace) (e1 e2 : TexelEvent) : Bool :=
  e1.loc == e2.loc && (e1.kind.isWrite || e2.kind.isWrite) && !eventsOrdered tr e1 e2

def checkTexelRaces (tr : TexelTrace) : List TexelRaceFinding :=
  tr.events.flatMap fun e1 => tr.events.filterMap fun e2 =>
    if decide (e1.pos < e2.pos) && isHazardPair tr e1 e2 then
      (classifyHazard e1.kind e2.kind).map fun hazard =>
        { pos1 := e1.pos, pos2 := e2.pos, pass1 := e1.passId, pass2 := e2.passId, loc := e1.loc, hazard }
    else none

theorem texelRace_disjoint_coords_safe (tr : TexelTrace) (e1 e2 : TexelEvent) (hne : e1.loc ≠ e2.loc) :
    isHazardPair tr e1 e2 = false := by
  simp [isHazardPair, beq_false_of_ne hne]

theorem texelRace_barrierScope_sound :
    (∀ (tr : TexelTrace) (e1 e2 : TexelEvent) (b : TexBarrierEv),
      b ∈ tr.barriers → b.passId = e1.passId → e1.passId = e2.passId →
      e1.pos < b.pos → b.pos < e2.pos → b.scope.coversTextures = true →
      isHazardPair tr e1 e2 = false) ∧
    (∀ (b : TexBarrierEv) (e1 e2 : TexelEvent),
      b.scope = .buffersOnly → b.texIds = [] → barrierOrders b e1 e2 = false) := by
  refine ⟨fun tr e1 e2 b hb hbp he12 h1b hb2 hcov => ?_, fun b e1 e2 hbuf hnil => by
    simp [barrierOrders, hbuf, hnil, TexBarrierScope.coversTextures]; intro _ _ _ _; decide⟩
  have hbo : barrierOrders b e1 e2 = true := by simp [barrierOrders, hbp, he12, h1b, hb2, hcov]
  have hany : tr.barriers.any (fun br => barrierOrders br e1 e2 || barrierOrders br e2 e1) = true :=
    List.any_eq_true.2 ⟨b, hb, by simp [hbo]⟩
  simp [isHazardPair, eventsOrdered, he12, hany]

theorem texelRace_unsync_detected (tr : TexelTrace) (e1 e2 : TexelEvent) (hz : TexHazardKind)
    (h1 : e1 ∈ tr.events) (h2 : e2 ∈ tr.events) (hpos : e1.pos < e2.pos)
    (hloc : e1.loc = e2.loc) (hcls : classifyHazard e1.kind e2.kind = some hz)
    (hunord : eventsOrdered tr e1 e2 = false) :
    { pos1 := e1.pos, pos2 := e2.pos, pass1 := e1.passId, pass2 := e2.passId,
      loc := e1.loc, hazard := hz } ∈ checkTexelRaces tr := by
  have hw : (e1.kind.isWrite || e2.kind.isWrite) = true := by
    cases hk1 : e1.kind <;> cases hk2 : e2.kind <;> rw [hk1, hk2] at hcls <;>
      first | decide | (simp [classifyHazard, TexAccessKind.isWrite, TexAccessKind.isRead] at hcls; cases hcls)
  exact List.mem_flatMap.2 ⟨e1, h1, List.mem_filterMap.2 ⟨e2, h2, by
    simp [isHazardPair, hpos, hloc, hw, hunord, hcls]⟩⟩

end AIRLean.Sem.TexelRace
