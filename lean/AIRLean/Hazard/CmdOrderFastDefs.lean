import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.Hazard.CmdOrderDefs

/-!
# Deciding `CmdOrder.verdict` on whole recordings — runtime definitions
-/

namespace AIRLean.CmdOrder
open Std

deriving instance Hashable for Node

section Tables
variable {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]

def group (l : List (α × β)) : HashMap α (List β) :=
  l.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) ∅

def table (l : List (α × β)) : HashMap α β := l.foldr (fun p m => m.insert p.1 p.2) ∅

end Tables

def hostEvSafeF (cbs : HashMap Nat CBInfo) (sigs : HashMap Nat (List EvCmd))
    (qsigs : HashMap Nat (List QEvCmd)) (hsigs : HashMap Nat (List HostEv))
    (c : Nat) (ci : CBInfo) (ev v hn : Nat) : Bool :=
  (hsigs.getD ev []).all (fun hs => !decide (v ≤ hs.v) || decide (hn < hs.n)) &&
  (qsigs.getD ev []).all (fun qs =>
    !decide (v ≤ qs.v) || decide (hn < qs.n) ||
      (ci.q != 0 && qs.q == ci.q && ci.commit.any (· < qs.n))) &&
  (sigs.getD ev []).all (fun g' =>
    !(g'.cb != c && decide (v ≤ g'.v)) || decide (hn < g'.n) ||
      match cbs[g'.cb]? with
      | some c' =>
        c'.commit.any (hn < ·) ||
        (!ci.mtl4 && !c'.mtl4 && ci.q != 0 && c'.q == ci.q &&
          match ci.queued, c'.queued with | some k1, some k2 => decide (k1 < k2) | _, _ => false)
      | none => false)

private abbrev cbsByQueue (t : Trace) : HashMap Nat (List (Nat × CBInfo)) :=
  group (t.cbs.filterMap fun p => if p.2.q == 0 then none else some (p.2.q, p))

def hostList (t : Trace) : List (Nat × Nat) :=
  let cbs := table t.cbs; let encsOf := group (t.encs.map fun p => (p.2.cb, p))
  let sigs := group (t.signals.map fun g => (g.ev, g))
  let qsigs := group (t.qSignals.map fun g => (g.ev, g))
  let hsigs := group (t.hostSig.map fun hs => (hs.ev, hs)); let cbsQ := cbsByQueue t
  t.cbs.filterMap (fun p => p.2.host.map (p.1, ·)) ++
    (t.hostEv.flatMap fun h => ((sigs.getD h.ev []).filter fun g =>
      decide (0 < g.v) && ((encsOf.getD g.cb []).all fun p => decide (p.2.n < g.n)) &&
      ((cbs[g.cb]?).any fun ci =>
        ci.commit.any (· < h.n) && hostEvSafeF cbs sigs qsigs hsigs g.cb ci g.ev g.v h.n) &&
      decide (g.v ≤ h.v) && decide (g.n < h.n)).map fun g => (g.cb, h.n)) ++
    (t.hostEv.flatMap fun h => ((qsigs.getD h.ev []).filter fun g =>
      decide (0 < g.v) && decide (g.v ≤ h.v) && decide (g.n < h.n)).flatMap fun g =>
        ((cbsQ.getD g.q []).filter fun p =>
          p.2.commit.any (· < g.n) &&
          hostEvSafeF cbs sigs qsigs hsigs p.1 p.2 g.ev g.v h.n).map fun p => (p.1, h.n))

structure Index where
  cb : HashMap Nat CBInfo
  enc : HashMap Nat EncInfo
  encsOf : HashMap Nat (List (Nat × EncInfo))
  encsAll : HashMap Nat (List EncInfo)
  cbsOfQ : HashMap Nat (List (Nat × CBInfo))
  vals : HashMap Nat (List Nat)
  host : HashMap Nat (List Nat)
  lax : HashMap Nat (List Nat)
  bnd : Nat
  eventsMonotonic : Bool := true

def index (t : Trace) : Index :=
  let hl := hostList t
  { cb := table t.cbs, enc := table t.encs,
    encsOf := group (t.encs.map fun p => (p.2.cb, p)),
    encsAll := group t.encs, cbsOfQ := cbsByQueue t,
    vals := group (t.signals.map (fun g => (g.ev, g.v)) ++ t.hostSig.map (fun h => (h.ev, h.v)) ++
      t.qSignals.map (fun g => (g.ev, g.v))),
    host := group hl, lax := group (hl ++ t.cbs.filterMap fun p => p.2.complete.map (p.1, ·)),
    bnd := bnd t, eventsMonotonic := eventsMonotonicB t }

def Index.encQ (ix : Index) (e : Nat) : Option Nat :=
  (ix.enc[e]?).bind fun i => (ix.cb[i.cb]?).bind CBInfo.queued

def Index.sameQEnc (ix : Index) (e1 e2 : Nat) : Bool :=
  match (ix.enc[e1]?).bind fun i => ix.cb[i.cb]?, (ix.enc[e2]?).bind fun i => ix.cb[i.cb]? with
  | some c1, some c2 => c1.q == 0 || c2.q == 0 || c1.q == c2.q
  | _, _ => true

def Index.fenceOrd (ix : Index) (u w : FenceEv) : Bool :=
  match ix.enc[u.enc]?, ix.enc[w.enc]? with
  | some i1, some i2 =>
    if i1.cb != i2.cb then
      match (ix.cb[i1.cb]?).bind CBInfo.queued, (ix.cb[i2.cb]?).bind CBInfo.queued with
      | some k1, some k2 => decide (k1 < k2) | _, _ => decide (u.n < w.n)
    else decide (u.n < w.n)
  | _, _ => decide (u.n < w.n)

def Index.useQ (ix : Index) (t : Trace) (o : Op) (u : Nat) : List Nat :=
  match ix.cb[o.cb]? with
  | some c =>
    if u ∈ o.bufs ∧ t.untracked u = false ∧ c.mtl4 = false ∧ (ix.enc[o.enc]?).all (!·.mtl4) ∧
        c.q ≠ 0 ∧ c.commit.isSome then [c.q] else []
  | none => []

def Index.tkey (ix : Index) (o : Op) : Nat := ((ix.cb[o.cb]?).bind CBInfo.queued).getD 0 * ix.bnd + o.n

/-! ## The edges -/

def sweep (W : Op → Bool) : List Op → Option Op → List Op → List (Node × Node)
  | [], _, _ => []
  | o :: l, lw, rs =>
    (lw.toList ++ (if W o then rs else [])).map (fun x => (Node.enc x.enc, Node.enc o.enc)) ++
      if W o then sweep W l (some o) [] else sweep W l lw (o :: rs)

def strictB (k : Op → Nat) : List Op → Bool
  | a :: b :: l => decide (k a < k b) && strictB k (b :: l)
  | _ => true

def chain : List Nat → List (Nat × Nat)
  | a :: b :: l => (if a < b then [(b, a)] else []) ++ chain (b :: l)
  | _ => []

section Edges
variable (t : Trace) (mw : Op → Nat → Bool) (ix : Index)

def fenceEdges : List (Node × Node) :=
  let waits := group ((t.fenceWait.filter (·.stages.isNone)).map fun w => (w.fence, w))
  (t.fenceUpd.filter (·.stages.isNone)).flatMap fun u => ((waits.getD u.fence []).filter fun w =>
    decide (u.enc ≠ w.enc ∧ ix.sameQEnc u.enc w.enc = true ∧ ix.fenceOrd u w = true)).map
    fun w => (Node.enc u.enc, Node.enc w.enc)

def tgroups : List ((Nat × Nat) × List Op) :=
  (group (t.ops.flatMap fun o => o.bufs.flatMap fun u => (ix.useQ t o u).map fun q => ((q, u), o))).toList.map
    fun p => (p.1, p.2.mergeSort fun a b => decide (ix.tkey a ≤ ix.tkey b))

def trackedOk : Bool := (tgroups t ix).all fun p => strictB ix.tkey p.2
def trackedEdges : List (Node × Node) := (tgroups t ix).flatMap fun p => sweep (fun o => mw o p.1.2) p.2 none []

def mlxEdges (bv : Bool) : List (Node × Node) :=
  let ups : HashMap (Option Nat) (List Mlx) := group ((t.mlx.filter (·.upd)).map fun m => (m.fence, m))
  let uv : HashMap (Option Nat) (List Nat) := group ((t.mlx.filter (·.upd)).filterMap fun m => m.v.map (m.fence, ·))
  (t.mlx.filter (!·.upd)).flatMap fun (m2 : Mlx) => ((ups.getD m2.fence []).filter fun (m1 : Mlx) =>
    decide (m1.enc ≠ m2.enc ∧ ∀ v ∈ m1.v.toList, ∀ w ∈ m2.v.toList,
      Releases bv (uv.getD m2.fence []) v w)).map fun m1 => (Node.enc m1.enc, Node.enc m2.enc)

def signalEdges : List (Node × Node) :=
  t.signals.flatMap fun g => ((ix.encsOf.getD g.cb []).filter fun p => decide (p.2.n < g.n)).map
    fun p => (Node.enc p.1, Node.ev g.ev g.v)

def qSignalEdges : List (Node × Node) :=
  t.qSignals.flatMap fun g => if g.q == 0 then [] else
    ((ix.cbsOfQ.getD g.q []).filter fun p => p.2.commit.any (· < g.n)).flatMap fun p =>
      (ix.encsOf.getD p.1 []).map fun q => (Node.enc q.1, Node.ev g.ev g.v)

def valueEdges : List (Node × Node) :=
  ix.vals.toList.flatMap fun p =>
    (chain (p.2.mergeSort fun a b => decide (a ≤ b))).map fun q => (Node.ev p.1 q.1, Node.ev p.1 q.2)

def waitEdges : List (Node × Node) :=
  t.waits.flatMap fun w => match least (ix.vals.getD w.ev []) w.v with
    | some v => ((ix.encsOf.getD w.cb []).filter fun p => decide (w.n < p.2.n)).map fun p => (Node.ev w.ev v, Node.enc p.1)
    | none => []

def qWaitEdges : List (Node × Node) :=
  t.qWaits.flatMap fun w => if w.q == 0 then [] else
    match least (ix.vals.getD w.ev []) w.v with
    | some v => ((ix.cbsOfQ.getD w.q []).filter fun p => p.2.commit.any (w.n < ·)).flatMap fun p =>
        (ix.encsOf.getD p.1 []).map fun q => (Node.ev w.ev v, Node.enc q.1)
    | none => []

def stepEdges : List (Node × Node) :=
  (t.cbs.flatMap fun p => match p.2.commit with
    | some s => (ix.encsOf.getD p.1 []).map fun q => (Node.step s, Node.enc q.1) | none => []) ++
  (t.signals.filterMap fun g => ((ix.cb[g.cb]?).bind (·.commit)).map fun s => (Node.step s, Node.ev g.ev g.v)) ++
  t.hostSig.map (fun h => (Node.step h.n, Node.ev h.ev h.v)) ++
  t.qSignals.map fun g => (Node.step g.n, Node.ev g.ev g.v)

def edgeList (bv : Bool) : List (Node × Node) :=
  (fenceEdges t ix ++ trackedEdges t mw ix ++ mlxEdges t bv ++
    signalEdges t ix ++ qSignalEdges t ix ++ (if bv then valueEdges ix else []) ++
    waitEdges t ix ++ qWaitEdges t ix ++ stepEdges t ix).filter fun e => e.1 != e.2

end Edges

/-! ## Search -/

private def topoRankAux (es : List (Node × Node)) (fifo : Bool) : HashMap Node Nat := Id.run do
  let mut adj : HashMap Node (List Node) := {}; let mut indeg : HashMap Node Nat := {}
  for (u, v) in es do
    adj := adj.insert u (v :: adj.getD u [])
    if !indeg.contains u then indeg := indeg.insert u 0
    indeg := indeg.insert v (indeg.getD v 0 + 1)
  let mut buf : Array Node := #[]
  for (u, d) in indeg.toList do if d == 0 then buf := buf.push u
  let mut rank : HashMap Node Nat := {}; let mut head : Nat := 0; let mut nextR : Nat := 0
  let mut fuel := indeg.size + es.length + 1
  while h : head < buf.size do
    if fuel == 0 then break
    fuel := fuel - 1
    let u := if fifo then buf[head] else buf[buf.size - 1]
    if fifo then head := head + 1 else buf := buf.pop
    rank := rank.insert u nextR; nextR := nextR + 1
    for v in adj.getD u [] do
      let d := indeg.getD v 0
      if d > 0 then
        let d' := d - 1; indeg := indeg.insert v d'
        if d' == 0 then buf := buf.push v
  return rank

def topoRank (es : List (Node × Node)) : HashMap Node Nat := topoRankAux es true
def topoRankRev (es : List (Node × Node)) : HashMap Node Nat := topoRankAux es false

def checkAcyclicRank (es : List (Node × Node)) (rank : HashMap Node Nat) : Bool :=
  es.all fun e => match rank[e.1]?, rank[e.2]? with | some ru, some rv => decide (ru < rv) | _, _ => false

structure DualRank where
  r1 : HashMap Node Nat
  r2 : HashMap Node Nat

def checkDualRank (es : List (Node × Node)) (dr : DualRank) : Bool :=
  checkAcyclicRank es dr.r1 && checkAcyclicRank es dr.r2

def dualRankUnreachable (dr : DualRank) (u v : Node) : Bool :=
  let le (r : HashMap Node Nat) := match r[u]?, r[v]? with | some a, some b => decide (b ≤ a) | _, _ => false
  le dr.r1 || le dr.r2

def acyclicB (t : Trace) (mw : Op → Nat → Bool) (ix : Index) : Bool :=
  let es := edgeList t mw ix false; checkAcyclicRank es (topoRank es)

structure Graph where
  succ : HashMap Node (List Node)
  pred : HashMap Node (List Node)
  fuel : Nat
  acyclic : Bool := true
  dualRank : Option DualRank := none

def graph (t : Trace) (mw : Op → Nat → Bool) (ix : Index) (bv : Bool) : Graph :=
  let es := edgeList t mw ix bv; let r1 := topoRank es; let ac := checkAcyclicRank es r1
  let dr := if ac then let r2 := topoRankRev es; if checkAcyclicRank es r2 then some { r1, r2 } else none else none
  { succ := group es, pred := group (es.map fun e => (e.2, e.1)), fuel := es.length + 1,
    acyclic := if bv then true else ac, dualRank := dr }

def search (adj : HashMap Node (List Node)) : Nat → List Node → HashSet Node → HashSet Node
  | 0, _, s | _ + 1, [], s => s
  | k + 1, x :: rest, s =>
    let ys := (adj.getD x []).filter fun y => !s.contains y
    search adj k (ys ++ rest) (ys.foldl (fun s y => s.insert y) s)

def closedB (adj : HashMap Node (List Node)) (s : HashSet Node) : Bool :=
  s.toList.all fun x => (adj.getD x []).all s.contains

def reach (adj : HashMap Node (List Node)) (fuel : Nat) (start : List Node) : Except String (HashSet Node) :=
  let s := search adj (fuel + start.length) start (start.foldl (fun s y => s.insert y) ∅)
  if closedB adj s && start.all s.contains then .ok s else .error "search ran out of fuel"

def stepMax (l : List Node) : Nat := l.foldl (fun m x => match x with | .step k => max m k | _ => m) 0

/-! ## The verdict -/

section Fast
variable (t : Trace) (mw : Op → Nat → Bool) (ix : Index)

def hopF (tm : HashMap Nat (List Nat)) (smax : Nat) (x : Nat) (b : Op) : Bool :=
  match ix.enc[x]? with
  | some i => i.cb != b.cb && (tm.getD i.cb []).any fun h =>
      (match (ix.cb[b.cb]?).bind (·.commit) with | some k => decide (h < k) | none => false) || decide (h < smax)
  | none => false

def encsIn (l : List Node) : List Nat := l.filterMap fun x => match x with | .enc e => some e | _ => none

def reachF (tm : HashMap Nat (List Nat)) (F B : HashSet Node) (a b : Op) : Bool :=
  F.contains (.enc b.enc) || let smax := stepMax B.toList; (a.enc :: encsIn F.toList).any fun x => hopF ix tm smax x b

def mayF (B : HashSet Node) (b : Op) : Bool :=
  B.toList.any fun x => match x with
    | .enc e => match ix.enc[b.enc]? with
      | some ib => (ix.encsAll.getD e []).any fun i => decide (ib.n ≤ i.n) | none => false
    | .step s => decide (b.n < s)
    | _ => false

def m4OrdF (tm : HashMap Nat (List Nat)) (F B : HashSet Node) (a b : Op) : Bool :=
  hasM4Cross t && a.enc != b.enc && (
    let fr := m4FenceReach t a; let encIds := t.encs.map Prod.fst
    m4DirectWith t fr a b ||
    (let smax := stepMax B.toList
     encIds.any fun em => em != b.enc &&
       ((m4OutWith t fr a em && B.contains (.enc em)) || (m4OutHopWith t fr a em && hopF ix tm smax em b))) ||
    encIds.any fun em => em != a.enc && F.contains (.enc em) && m4In t em b)

def pick (o w : Bool) : Verdict := if o then .ordered else if w then .serialized else .unordered

def verdictOfSets (a b : Op) (sc : Bool) (ft bt ff bf : HashSet Node) : Verdict :=
  let may := mayF ix bf b
  pick ((a.enc != b.enc && (reachF ix ix.host ft bt a b || m4OrdF t ix ix.host ft bt a b)) ||
      (may && reachF ix ix.host ff bf b a) || m4OrdF t ix ix.host ff bf b a)
    ((a.enc != b.enc && !sc && (reachF ix ix.lax ft bt a b || m4OrdF t ix ix.lax ft bt a b)) ||
      (may && reachF ix ix.lax ff bf b a) || m4OrdF t ix ix.lax ff bf b a)

def verdictFast (gt gf : Graph) (a b : Op) (u : Nat) : Except String Verdict := do
  let sc := decide (Shortcut t a b u)
  if (a.enc == b.enc && decide (IntraOrdered t a b u)) || (a.enc != b.enc && sc) then return .ordered
  let ft ← reach gt.succ gt.fuel (gt.succ.getD (.enc a.enc) [])
  let bt ← reach gt.pred gt.fuel [.enc b.enc]
  let ff ← reach gf.succ gf.fuel (gf.succ.getD (.enc b.enc) [])
  let bf ← reach gf.pred gf.fuel [.enc a.enc]
  return verdictOfSets t ix a b sc ft bt ff bf

structure ReachCache where
  fwdT : HashMap Nat (HashSet Node) := {}
  bwdT : HashMap Nat (HashSet Node) := {}
  fwdF : HashMap Nat (HashSet Node) := {}
  bwdF : HashMap Nat (HashSet Node) := {}

def ReachCache.empty : ReachCache := {}

def ReachCache.Ok (gt gf : Graph) (c : ReachCache) : Prop :=
  (∀ e s, c.fwdT[e]? = some s → reach gt.succ gt.fuel (gt.succ.getD (.enc e) []) = .ok s) ∧
  (∀ e s, c.bwdT[e]? = some s → reach gt.pred gt.fuel [.enc e] = .ok s) ∧
  (∀ e s, c.fwdF[e]? = some s → reach gf.succ gf.fuel (gf.succ.getD (.enc e) []) = .ok s) ∧
  (∀ e s, c.bwdF[e]? = some s → reach gf.pred gf.fuel [.enc e] = .ok s)

def cachedMapReach (adj : HashMap Node (List Node)) (fuel : Nat) (start : List Node)
    (e : Nat) (m : HashMap Nat (HashSet Node)) : Except String (HashSet Node × HashMap Nat (HashSet Node)) :=
  match m[e]? with
  | some s => .ok (s, m)
  | none => match reach adj fuel start with | .ok s => .ok (s, m.insert e s) | .error err => .error err

def stepCache (adj : HashMap Node (List Node)) (fuel : Nat) (start : List Node)
    (e : Nat) (m : HashMap Nat (HashSet Node)) (c : ReachCache)
    (upd : HashMap Nat (HashSet Node) → ReachCache)
    (k : HashSet Node → ReachCache → Except String Verdict × ReachCache) :
    Except String Verdict × ReachCache :=
  match cachedMapReach adj fuel start e m with
  | .error err => (.error err, c)
  | .ok (s, m') => k s (upd m')

def verdictFastCached (gt gf : Graph) (c : ReachCache) (a b : Op) (u : Nat) :
    Except String Verdict × ReachCache :=
  let sc := decide (Shortcut t a b u)
  if (a.enc == b.enc && decide (IntraOrdered t a b u)) || (a.enc != b.enc && sc) then (.ok .ordered, c)
  else
    stepCache gt.succ gt.fuel (gt.succ.getD (.enc a.enc) []) a.enc c.fwdT c ({ c with fwdT := · }) fun ft c1 =>
    stepCache gt.pred gt.fuel [.enc b.enc] b.enc c1.bwdT c1 ({ c1 with bwdT := · }) fun bt c2 =>
    stepCache gf.succ gf.fuel (gf.succ.getD (.enc b.enc) []) b.enc c2.fwdF c2 ({ c2 with fwdF := · }) fun ff c3 =>
    stepCache gf.pred gf.fuel [.enc a.enc] a.enc c3.bwdF c3 ({ c3 with bwdF := · }) fun bf c4 =>
      (.ok (verdictOfSets t ix a b sc ft bt ff bf), c4)

end Fast

end AIRLean.CmdOrder
