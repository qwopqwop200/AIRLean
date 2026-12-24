import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.Hazard.CmdOrder

/-!
# Deciding `CmdOrder.verdict` on whole recordings

Closing node lists under an edge list built by deciding `GE` on every pair of nodes is cubic
and more in the trace, too slow for a recording. Here `verdict` is decided in time about
linear in the trace per query:

* the edges of `GE` are built from hash tables of the trace (`edgeList`): fences by fence, MLX fence
  kernels by fence word, signals and waits by event (the values of an event chained from each to
  the next lower one, which has the same closure as `GE`'s edge to every lower value), command
  buffers' encoders by command buffer, tracked resources by one sweep per (queue, buffer) in
  `tkey` order (`sweep`, the loop of `Order._tracked_edges`);
* reachability is a breadth-first search whose result is accepted only after a check that it is
  closed under the edges (`closedB`): a closed set holding the start holds everything reachable,
  whatever the search did (`closed_star`);
* host hops compare a completion time with the latest host step that reaches the target.

The proved direction is the one zero false positives needs: every `GE` edge is a path of the
built edges (`ge_plus`), so the sets found contain everything `Star (GE ..)` reaches, and
**`verdictFast_sound`**: when `verdictFast` says "unordered", so does `verdict` (then
`CmdOrder.definite_sound` applies). A wrong "ordered" from here could only hide a race; its
answers on random traces and on every recording in tests/ are pinned by
`tests/lean/test_lean_hazard.py`.
Checks that fail (a tracked group whose keys are not strictly increasing, a set that is not
closed) give an error, never a verdict.
-/

namespace AIRLean.CmdOrder
open Std

deriving instance Hashable for Node

/-! ## Tables -/

section Tables
variable {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]

/-- The values of each key of `l`. -/
def group (l : List (α × β)) : HashMap α (List β) :=
  l.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) ∅

theorem mem_foldl_group (k : α) (v : β) : ∀ (l : List (α × β)) (m : HashMap α (List β)),
    v ∈ (l.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) m).getD k [] ↔
      v ∈ m.getD k [] ∨ (k, v) ∈ l
  | [], m => by simp
  | (k', v') :: l, m => by
    rw [List.foldl_cons, mem_foldl_group k v l, HashMap.getD_insert]
    by_cases h : k' = k
    · subst h
      simp only [beq_self_eq_true, ite_true, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    · have hb : (k' == k) = false := by simp [h]
      simp only [hb, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | ⟨h1, _⟩ | h1)
        · exact Or.inl h1
        · exact absurd h1.symm h
        · exact Or.inr h1

theorem mem_group {l : List (α × β)} {k : α} {v : β} : v ∈ (group l).getD k [] ↔ (k, v) ∈ l := by
  unfold group; rw [mem_foldl_group]; simp

theorem group_toList {l : List (α × β)} {k : α} {v : β} (h : (k, v) ∈ l) :
    (k, (group l).getD k []) ∈ (group l).toList := by
  rw [HashMap.mem_toList_iff_getElem?_eq_some]
  have hv : v ∈ (group l).getD k [] := mem_group.mpr h
  rw [HashMap.getD_eq_getD_getElem?] at hv ⊢
  cases hx : (group l)[k]? with
  | none => rw [hx] at hv; simp at hv
  | some x => rfl

/-- `List.lookup` as a hash table (the first entry of a key wins). -/
def table (l : List (α × β)) : HashMap α β := l.foldr (fun p m => m.insert p.1 p.2) ∅

theorem table_get : ∀ (l : List (α × β)) (k : α), (table l)[k]? = l.lookup k
  | [], _ => by simp [table]
  | (k', v') :: l, k => by
    have ih := table_get l k
    unfold table at ih ⊢
    rw [List.foldr_cons, HashMap.getElem?_insert, ih, List.lookup_cons]
    by_cases h : k = k'
    · subst h; simp
    · have h1 : (k' == k) = false := by simp [Ne.symm h]
      have h2 : (k == k') = false := by simp [h]
      simp [h1, h2]

end Tables

/-! ## The trace's tables -/

/-- Fast table-backed check matching `hostEvSafe`. -/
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
          match ci.queued, c'.queued with
          | some k1, some k2 => decide (k1 < k2)
          | _, _ => false)
      | none => false)

/-- The times `hostTimes` lists, by command buffer (`index`). -/
def hostList (t : Trace) : List (Nat × Nat) :=
  let cbs := table t.cbs
  let encsOf := group (t.encs.map fun p => (p.2.cb, p))
  let sigs := group (t.signals.map fun g => (g.ev, g))
  let qsigs := group (t.qSignals.map fun g => (g.ev, g))
  let hsigs := group (t.hostSig.map fun hs => (hs.ev, hs))
  let cbsQ := group (t.cbs.filterMap fun p => if p.2.q == 0 then none else some (p.2.q, p))
  t.cbs.filterMap (fun p => p.2.host.map (p.1, ·)) ++
    (t.hostEv.flatMap fun h => ((sigs.getD h.ev []).filter fun g =>
      decide (0 < g.v) &&
      ((encsOf.getD g.cb []).all fun p => decide (p.2.n < g.n)) &&
      ((cbs[g.cb]?).any fun ci =>
        ci.commit.any (· < h.n) && hostEvSafeF cbs sigs qsigs hsigs g.cb ci g.ev g.v h.n) &&
      decide (g.v ≤ h.v) && decide (g.n < h.n)).map fun g => (g.cb, h.n)) ++
    (t.hostEv.flatMap fun h => ((qsigs.getD h.ev []).filter fun g =>
      decide (0 < g.v) && decide (g.v ≤ h.v) && decide (g.n < h.n)).flatMap fun g =>
        ((cbsQ.getD g.q []).filter fun p =>
          p.2.commit.any (· < g.n) &&
          hostEvSafeF cbs sigs qsigs hsigs p.1 p.2 g.ev g.v h.n).map fun p => (p.1, h.n))

/-- Hash tables of a trace, built once. -/
structure Index where
  cb : HashMap Nat CBInfo
  enc : HashMap Nat EncInfo
  encsOf : HashMap Nat (List (Nat × EncInfo))   -- the encoders of each command buffer
  encsAll : HashMap Nat (List EncInfo)          -- every entry of an encoder id
  cbsOfQ : HashMap Nat (List (Nat × CBInfo))    -- the command buffers of each known queue
  vals : HashMap Nat (List Nat)                 -- `vals`
  host : HashMap Nat (List Nat)                 -- `hostTimes`
  lax : HashMap Nat (List Nat)                  -- `laxTimes`
  bnd : Nat
  eventsMonotonic : Bool := true

def index (t : Trace) : Index :=
  let hl := hostList t
  { cb := table t.cbs, enc := table t.encs,
    encsOf := group (t.encs.map fun p => (p.2.cb, p)),
    encsAll := group t.encs,
    cbsOfQ := group (t.cbs.filterMap fun p => if p.2.q == 0 then none else some (p.2.q, p)),
    vals := group (t.signals.map (fun g => (g.ev, g.v)) ++ t.hostSig.map (fun h => (h.ev, h.v)) ++
      t.qSignals.map (fun g => (g.ev, g.v))),
    host := group hl,
    lax := group (hl ++ t.cbs.filterMap fun p => p.2.complete.map (p.1, ·)),
    bnd := bnd t,
    eventsMonotonic := eventsMonotonicB t }

/-- `encQueued`. -/
def Index.encQ (ix : Index) (e : Nat) : Option Nat :=
  (ix.enc[e]?).bind fun i => (ix.cb[i.cb]?).bind CBInfo.queued

/-- `sameQueueEnc`. -/
def Index.sameQEnc (ix : Index) (e1 e2 : Nat) : Bool :=
  match (ix.enc[e1]?).bind fun i => ix.cb[i.cb]?, (ix.enc[e2]?).bind fun i => ix.cb[i.cb]? with
  | some c1, some c2 => c1.q == 0 || c2.q == 0 || c1.q == c2.q
  | _, _ => true

/-- `fenceOrder`. -/
def Index.fenceOrd (ix : Index) (u w : FenceEv) : Bool :=
  match ix.enc[u.enc]?, ix.enc[w.enc]? with
  | some i1, some i2 =>
    if i1.cb != i2.cb then
      match (ix.cb[i1.cb]?).bind CBInfo.queued, (ix.cb[i2.cb]?).bind CBInfo.queued with
      | some k1, some k2 => decide (k1 < k2)
      | _, _ => decide (u.n < w.n)
    else decide (u.n < w.n)
  | _, _ => decide (u.n < w.n)

/-- `useQ`. -/
def Index.useQ (ix : Index) (t : Trace) (o : Op) (u : Nat) : List Nat :=
  match ix.cb[o.cb]? with
  | some c =>
    if u ∈ o.bufs ∧ t.untracked u = false ∧ c.mtl4 = false ∧ (ix.enc[o.enc]?).all (!·.mtl4) ∧
        c.q ≠ 0 ∧ c.commit.isSome then [c.q] else []
  | none => []

/-- `tkey`. -/
def Index.tkey (ix : Index) (o : Op) : Nat := ((ix.cb[o.cb]?).bind CBInfo.queued).getD 0 * ix.bnd + o.n

/-! ## The edges -/

/-- `Order._tracked_edges` on one (queue, buffer) group in `tkey` order: the last writer precedes
every later operation, the readers since the last writer precede the next writer (`W`: may
write). -/
def sweep (W : Op → Bool) : List Op → Option Op → List Op → List (Node × Node)
  | [], _, _ => []
  | o :: l, lw, rs =>
    (lw.toList ++ (if W o then rs else [])).map (fun x => (Node.enc x.enc, Node.enc o.enc)) ++
      if W o then sweep W l (some o) [] else sweep W l lw (o :: rs)

/-- Keys strictly increasing along the list. -/
def strictB (k : Op → Nat) : List Op → Bool
  | a :: b :: l => decide (k a < k b) && strictB k (b :: l)
  | _ => true

/-- `[(b, a)]` for each step `a < b` of a sorted list. -/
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

/-- The operations of each (queue, buffer) that `_tracked_edges` looks at, in `tkey` order. -/
def tgroups : List ((Nat × Nat) × List Op) :=
  (group (t.ops.flatMap fun o => o.bufs.flatMap fun u => (ix.useQ t o u).map fun q => ((q, u), o))).toList.map
    fun p => (p.1, p.2.mergeSort fun a b => decide (ix.tkey a ≤ ix.tkey b))

def trackedOk : Bool := (tgroups t ix).all fun p => strictB ix.tkey p.2

def trackedEdges : List (Node × Node) :=
  (tgroups t ix).flatMap fun p => sweep (fun o => mw o p.1.2) p.2 none []

def mlxEdges (bv : Bool) : List (Node × Node) :=
  let ups : HashMap (Option Nat) (List Mlx) := group ((t.mlx.filter (·.upd)).map fun m => (m.fence, m))
  let uv : HashMap (Option Nat) (List Nat) :=
    group ((t.mlx.filter (·.upd)).filterMap fun m => m.v.map (m.fence, ·))
  (t.mlx.filter (!·.upd)).flatMap fun (m2 : Mlx) => ((ups.getD m2.fence []).filter fun (m1 : Mlx) =>
    decide (m1.enc ≠ m2.enc ∧ ∀ v ∈ m1.v.toList, ∀ w ∈ m2.v.toList,
      Releases bv (uv.getD m2.fence []) v w)).map fun m1 => (Node.enc m1.enc, Node.enc m2.enc)

def signalEdges : List (Node × Node) :=
  t.signals.flatMap fun g => ((ix.encsOf.getD g.cb []).filter fun p => decide (p.2.n < g.n)).map
    fun p => (Node.enc p.1, Node.ev g.ev g.v)

def qSignalEdges : List (Node × Node) :=
  t.qSignals.flatMap fun g =>
    if g.q == 0 then [] else
    ((ix.cbsOfQ.getD g.q []).filter fun p => p.2.commit.any (· < g.n)).flatMap fun p =>
      (ix.encsOf.getD p.1 []).map fun q => (Node.enc q.1, Node.ev g.ev g.v)

def valueEdges : List (Node × Node) :=
  ix.vals.toList.flatMap fun p =>
    (chain (p.2.mergeSort fun a b => decide (a ≤ b))).map fun q => (Node.ev p.1 q.1, Node.ev p.1 q.2)

def waitEdges : List (Node × Node) :=
  t.waits.flatMap fun w => match least (ix.vals.getD w.ev []) w.v with
    | some v => ((ix.encsOf.getD w.cb []).filter fun p => decide (w.n < p.2.n)).map
        fun p => (Node.ev w.ev v, Node.enc p.1)
    | none => []

def qWaitEdges : List (Node × Node) :=
  t.qWaits.flatMap fun w =>
    if w.q == 0 then [] else
    match least (ix.vals.getD w.ev []) w.v with
    | some v =>
      ((ix.cbsOfQ.getD w.q []).filter fun p => p.2.commit.any (w.n < ·)).flatMap fun p =>
        (ix.encsOf.getD p.1 []).map fun q => (Node.ev w.ev v, Node.enc q.1)
    | none => []

def stepEdges : List (Node × Node) :=
  (t.cbs.flatMap fun p => match p.2.commit with
    | some s => (ix.encsOf.getD p.1 []).map fun q => (Node.step s, Node.enc q.1)
    | none => []) ++
  (t.signals.filterMap fun g =>
    ((ix.cb[g.cb]?).bind (·.commit)).map fun s => (Node.step s, Node.ev g.ev g.v)) ++
  t.hostSig.map (fun h => (Node.step h.n, Node.ev h.ev h.v)) ++
  t.qSignals.map fun g => (Node.step g.n, Node.ev g.ev g.v)

/-- The edges of `GE bv`, up to paths (`ge_plus`). -/
def edgeList (bv : Bool) : List (Node × Node) :=
  (fenceEdges t ix ++ trackedEdges t mw ix ++ mlxEdges t bv ++
    signalEdges t ix ++ qSignalEdges t ix ++
    (if bv then valueEdges ix else []) ++ waitEdges t ix ++ qWaitEdges t ix ++
    stepEdges t ix).filter
    fun e => e.1 != e.2

end Edges

/-! ## Search -/

/-- Compute a candidate topological rank map on `es` via Kahn's algorithm (untrusted;
verified by `checkAcyclicRank`). -/
def topoRank (es : List (Node × Node)) : HashMap Node Nat := Id.run do
  let mut adj : HashMap Node (List Node) := {}
  let mut indeg : HashMap Node Nat := {}
  for (u, v) in es do
    adj := adj.insert u (v :: adj.getD u [])
    if !indeg.contains u then indeg := indeg.insert u 0
    indeg := indeg.insert v (indeg.getD v 0 + 1)
  let mut q : Array Node := #[]
  for (u, d) in indeg.toList do
    if d == 0 then q := q.push u
  let mut rank : HashMap Node Nat := {}
  let mut head : Nat := 0
  let mut nextR : Nat := 0
  let mut fuel := indeg.size + es.length + 1
  while h : head < q.size do
    if fuel == 0 then break
    fuel := fuel - 1
    let u := q[head]
    head := head + 1
    rank := rank.insert u nextR
    nextR := nextR + 1
    for v in adj.getD u [] do
      let d := indeg.getD v 0
      if d > 0 then
        let d' := d - 1
        indeg := indeg.insert v d'
        if d' == 0 then q := q.push v
  return rank

/-- Compute a second candidate topological rank map on `es` via Kahn's algorithm using a LIFO
stack (popping ready nodes in reverse order so independent branches receive inverted relative
ranks compared to `topoRank`; untrusted, verified by `checkAcyclicRank`). -/
def topoRankRev (es : List (Node × Node)) : HashMap Node Nat := Id.run do
  let mut adj : HashMap Node (List Node) := {}
  let mut indeg : HashMap Node Nat := {}
  for (u, v) in es do
    adj := adj.insert u (v :: adj.getD u [])
    if !indeg.contains u then indeg := indeg.insert u 0
    indeg := indeg.insert v (indeg.getD v 0 + 1)
  let mut stk : Array Node := #[]
  for (u, d) in indeg.toList do
    if d == 0 then stk := stk.push u
  let mut rank : HashMap Node Nat := {}
  let mut nextR : Nat := 0
  let mut fuel := indeg.size + es.length + 1
  while h : 0 < stk.size do
    if fuel == 0 then break
    fuel := fuel - 1
    let u := stk[stk.size - 1]
    stk := stk.pop
    rank := rank.insert u nextR
    nextR := nextR + 1
    for v in adj.getD u [] do
      let d := indeg.getD v 0
      if d > 0 then
        let d' := d - 1
        indeg := indeg.insert v d'
        if d' == 0 then stk := stk.push v
  return rank

/-- Certified DAG check: every edge `(u, v) ∈ es` strictly increases `rank`. -/
def checkAcyclicRank (es : List (Node × Node)) (rank : HashMap Node Nat) : Bool :=
  es.all fun e => match rank[e.1]?, rank[e.2]? with
    | some ru, some rv => decide (ru < rv)
    | _, _ => false

/-- Pair of certified topological rank maps on a DAG. -/
structure DualRank where
  r1 : HashMap Node Nat
  r2 : HashMap Node Nat

/-- Certified dual-rank check: every edge `(u, v) ∈ es` strictly increases both `dr.r1` and `dr.r2`. -/
def checkDualRank (es : List (Node × Node)) (dr : DualRank) : Bool :=
  checkAcyclicRank es dr.r1 && checkAcyclicRank es dr.r2

/-- O(1) proved non-reachability query from a certified `DualRank`:
if either rank map assigns `rank[v] ≤ rank[u]`, then no non-empty path from `u` to `v` exists. -/
def dualRankUnreachable (dr : DualRank) (u v : Node) : Bool :=
  (match dr.r1[u]?, dr.r1[v]? with | some a, some b => decide (b ≤ a) | _, _ => false) ||
  (match dr.r2[u]?, dr.r2[v]? with | some a, some b => decide (b ≤ a) | _, _ => false)

/-- Whether the exact graph `edgeList t mw ix false` is certified acyclic. -/
def acyclicB (t : Trace) (mw : Op → Nat → Bool) (ix : Index) : Bool :=
  let es := edgeList t mw ix false
  checkAcyclicRank es (topoRank es)

/-- Successors and predecessors, plus `acyclic` (certified DAG check on `bv = false`) and
optional certified `dualRank` for O(1) non-reachability queries. -/
structure Graph where
  succ : HashMap Node (List Node)
  pred : HashMap Node (List Node)
  fuel : Nat
  acyclic : Bool := true
  dualRank : Option DualRank := none

def graph (t : Trace) (mw : Op → Nat → Bool) (ix : Index) (bv : Bool) : Graph :=
  let es := edgeList t mw ix bv
  let r1 := topoRank es
  let ac := checkAcyclicRank es r1
  let dr :=
    if ac then
      let r2 := topoRankRev es
      if checkAcyclicRank es r2 then some { r1 := r1, r2 := r2 } else none
    else none
  { succ := group es, pred := group (es.map fun e => (e.2, e.1)), fuel := es.length + 1,
    acyclic := if bv then true else ac,
    dualRank := dr }

/-- Breadth-first search (its result is checked by `closedB`, not trusted). -/
def search (adj : HashMap Node (List Node)) : Nat → List Node → HashSet Node → HashSet Node
  | 0, _, s => s
  | _ + 1, [], s => s
  | k + 1, x :: rest, s =>
    let ys := (adj.getD x []).filter fun y => !s.contains y
    search adj k (ys ++ rest) (ys.foldl (fun s y => s.insert y) s)

/-- Every successor of a member is a member. -/
def closedB (adj : HashMap Node (List Node)) (s : HashSet Node) : Bool :=
  s.toList.all fun x => (adj.getD x []).all s.contains

/-- The nodes `start` reaches in `adj`, checked closed. -/
def reach (adj : HashMap Node (List Node)) (fuel : Nat) (start : List Node) :
    Except String (HashSet Node) :=
  let s := search adj (fuel + start.length) start (start.foldl (fun s y => s.insert y) ∅)
  if closedB adj s && start.all s.contains then .ok s else .error "search ran out of fuel"

/-- The latest host step in `l` (0: none). -/
def stepMax (l : List Node) : Nat :=
  l.foldl (fun m x => match x with | .step k => max m k | _ => m) 0

/-! ## The verdict -/

section Fast
variable (t : Trace) (mw : Op → Nat → Bool) (ix : Index)

/-- `HopR` with completion times `tm` and `smax`, the latest host step that reaches `b`. -/
def hopF (tm : HashMap Nat (List Nat)) (smax : Nat) (x : Nat) (b : Op) : Bool :=
  match ix.enc[x]? with
  | some i => i.cb != b.cb && (tm.getD i.cb []).any fun h =>
      (match (ix.cb[b.cb]?).bind (·.commit) with
       | some k => decide (h < k)
       | none => false) || decide (h < smax)
  | none => false

/-- The encoders in a node list. -/
def encsIn (l : List Node) : List Nat := l.filterMap fun x => match x with | .enc e => some e | _ => none

/-- `ReachR` from `a` to `b`: `F` holds every node a path of at least one edge from `a`'s encoder
reaches, `B` every node that reaches `b`'s encoder. -/
def reachF (tm : HashMap Nat (List Nat)) (F B : HashSet Node) (a b : Op) : Bool :=
  F.contains (.enc b.enc) ||
    let smax := stepMax B.toList
    (a.enc :: encsIn F.toList).any fun x => hopF ix tm smax x b

/-- `MayReachR b a`: `B` holds every node that reaches `a`'s encoder. -/
def mayF (B : HashSet Node) (b : Op) : Bool :=
  B.toList.any fun x => match x with
    | .enc e => match ix.enc[b.enc]? with
      | some ib => (ix.encsAll.getD e []).any fun i => decide (ib.n ≤ i.n)
      | none => false
    | .step s => decide (b.n < s)
    | _ => false

/-- Fast stage/position/visibility-exact Metal 4 cross-encoder check (`M4Ord`), using the
already-computed forward (`F`) and backward (`B`) reachability sets of `GE`. O(1) false on all
Metal 3 traces (`!hasM4Cross t`). -/
def m4OrdF (tm : HashMap Nat (List Nat)) (F B : HashSet Node) (a b : Op) : Bool :=
  hasM4Cross t && a.enc != b.enc && (
    let fr := m4FenceReach t a
    m4DirectWith t fr a b ||
    (let smax := stepMax B.toList
     (t.encs.map Prod.fst).any fun em =>
       em != b.enc &&
         ((m4OutWith t fr a em && B.contains (.enc em)) ||
          (m4OutHopWith t fr a em && hopF ix tm smax em b))) ||
    (t.encs.map Prod.fst).any fun em =>
      em != a.enc && F.contains (.enc em) && m4In t em b)

/-- `verdictR`'s choice, from "ordered" and "serialised". -/
def pick (o w : Bool) : Verdict := if o then .ordered else if w then .serialized else .unordered

/-- The verdict on `a` (encoded first) and `b` on buffer `u`, from the graphs `gt` (forward,
`bv = true`) and `gf` (`bv = false`); an error when a search fails its check. -/
def verdictFast (gt gf : Graph) (a b : Op) (u : Nat) : Except String Verdict :=
  let sc := decide (Shortcut t a b u)
  if (a.enc == b.enc && decide (IntraOrdered t a b u)) || (a.enc != b.enc && sc) then .ok .ordered
  else
    match reach gt.succ gt.fuel (gt.succ.getD (.enc a.enc) []), reach gt.pred gt.fuel [.enc b.enc],
      reach gf.succ gf.fuel (gf.succ.getD (.enc b.enc) []), reach gf.pred gf.fuel [.enc a.enc] with
    | .ok ft, .ok bt, .ok ff, .ok bf =>
      let may := mayF ix bf b
      .ok (pick ((a.enc != b.enc && (reachF ix ix.host ft bt a b || m4OrdF t ix ix.host ft bt a b)) ||
          (may && reachF ix ix.host ff bf b a) || m4OrdF t ix ix.host ff bf b a)
        ((a.enc != b.enc && !sc && (reachF ix ix.lax ft bt a b || m4OrdF t ix ix.lax ft bt a b)) ||
          (may && reachF ix ix.lax ff bf b a) || m4OrdF t ix ix.lax ff bf b a))
    | .error e, _, _, _ => .error e
    | _, .error e, _, _ => .error e
    | _, _, .error e, _ => .error e
    | _, _, _, .error e => .error e

/-- Per-encoder memoization of the four BFS reachability sets used by `verdictFast`. -/
structure ReachCache where
  fwdT : HashMap Nat (HashSet Node) := {}
  bwdT : HashMap Nat (HashSet Node) := {}
  fwdF : HashMap Nat (HashSet Node) := {}
  bwdF : HashMap Nat (HashSet Node) := {}

def ReachCache.empty : ReachCache := {}

/-- Every cached reachability set equals the checked `reach` result on `(gt, gf)`. -/
def ReachCache.Ok (gt gf : Graph) (c : ReachCache) : Prop :=
  (∀ e s, c.fwdT[e]? = some s → reach gt.succ gt.fuel (gt.succ.getD (.enc e) []) = .ok s) ∧
  (∀ e s, c.bwdT[e]? = some s → reach gt.pred gt.fuel [.enc e] = .ok s) ∧
  (∀ e s, c.fwdF[e]? = some s → reach gf.succ gf.fuel (gf.succ.getD (.enc e) []) = .ok s) ∧
  (∀ e s, c.bwdF[e]? = some s → reach gf.pred gf.fuel [.enc e] = .ok s)

def cachedMapReach (adj : HashMap Node (List Node)) (fuel : Nat) (start : List Node)
    (e : Nat) (m : HashMap Nat (HashSet Node)) :
    Except String (HashSet Node × HashMap Nat (HashSet Node)) :=
  match m[e]? with
  | some s => .ok (s, m)
  | none =>
    match reach adj fuel start with
    | .ok s => .ok (s, m.insert e s)
    | .error err => .error err

/-- Cached equivalent of `verdictFast` that memoizes each encoder's four BFS reachability sets
across pairs of the same trace (`verdictFastCached_eq`). -/
def verdictFastCached (gt gf : Graph) (c : ReachCache) (a b : Op) (u : Nat) :
    Except String Verdict × ReachCache :=
  let sc := decide (Shortcut t a b u)
  if (a.enc == b.enc && decide (IntraOrdered t a b u)) || (a.enc != b.enc && sc) then
    (.ok .ordered, c)
  else
    match cachedMapReach gt.succ gt.fuel (gt.succ.getD (.enc a.enc) []) a.enc c.fwdT with
    | .error e => (.error e, c)
    | .ok (ft, fwdT') =>
      let c1 := { c with fwdT := fwdT' }
      match cachedMapReach gt.pred gt.fuel [.enc b.enc] b.enc c1.bwdT with
      | .error e => (.error e, c1)
      | .ok (bt, bwdT') =>
        let c2 := { c1 with bwdT := bwdT' }
        match cachedMapReach gf.succ gf.fuel (gf.succ.getD (.enc b.enc) []) b.enc c2.fwdF with
        | .error e => (.error e, c2)
        | .ok (ff, fwdF') =>
          let c3 := { c2 with fwdF := fwdF' }
          match cachedMapReach gf.pred gf.fuel [.enc a.enc] a.enc c3.bwdF with
          | .error e => (.error e, c3)
          | .ok (bf, bwdF') =>
            let c4 := { c3 with bwdF := bwdF' }
            let may := mayF ix bf b
            (.ok (pick ((a.enc != b.enc && (reachF ix ix.host ft bt a b || m4OrdF t ix ix.host ft bt a b)) ||
                (may && reachF ix ix.host ff bf b a) || m4OrdF t ix ix.host ff bf b a)
              ((a.enc != b.enc && !sc && (reachF ix ix.lax ft bt a b || m4OrdF t ix ix.lax ft bt a b)) ||
                (may && reachF ix ix.lax ff bf b a) || m4OrdF t ix ix.lax ff bf b a)), c4)

end Fast

/-! ## Proofs: the tables -/

section IndexLemmas
variable (t : Trace)

theorem index_cb (c : Nat) : (index t).cb[c]? = t.cb c := table_get t.cbs c

theorem index_enc (e : Nat) : (index t).enc[e]? = t.enc e := table_get t.encs e

theorem index_encQ (e : Nat) : (index t).encQ e = encQueued t e := by
  simp only [Index.encQ, index_cb, index_enc, encQueued, queuedOf]

theorem index_sameQEnc (e1 e2 : Nat) : (index t).sameQEnc e1 e2 = sameQueueEnc t e1 e2 := by
  simp only [Index.sameQEnc, sameQueueEnc, index_enc, index_cb]; rfl

theorem index_fenceOrd (u w : FenceEv) : (index t).fenceOrd u w = fenceOrder t u w := by
  simp only [Index.fenceOrd, fenceOrder, index_enc, index_cb, queuedOf]; rfl

theorem index_useQ (o : Op) (u : Nat) : (index t).useQ t o u = useQ t o u := by
  unfold Index.useQ useQ; rw [index_cb, index_enc]; rfl

theorem index_tkey (o : Op) : (index t).tkey o = tkey t o := by
  simp only [Index.tkey, index_cb, tkey, qpos, queuedOf]; rfl

theorem index_eventsMonotonic : (index t).eventsMonotonic = eventsMonotonicB t := rfl

theorem mem_index_vals {ev v : Nat} : v ∈ (index t).vals.getD ev [] ↔ v ∈ vals t ev := by
  show v ∈ (group _).getD ev [] ↔ _
  rw [mem_group]
  simp only [vals, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, beq_iff_eq]
  constructor
  · rintro ((⟨g, h1, h2, h3⟩ | ⟨g, h1, h2, h3⟩) | ⟨g, h1, h2, h3⟩)
    · exact Or.inl (Or.inl ⟨g, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl (Or.inr ⟨g, ⟨h1, h2⟩, h3⟩)
    · exact Or.inr ⟨g, ⟨h1, h2⟩, h3⟩
  · rintro ((⟨g, ⟨h1, h2⟩, h3⟩ | ⟨g, ⟨h1, h2⟩, h3⟩) | ⟨g, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl (Or.inl ⟨g, h1, h2, h3⟩)
    · exact Or.inl (Or.inr ⟨g, h1, h2, h3⟩)
    · exact Or.inr ⟨g, h1, h2, h3⟩

theorem encsOf_index {e : Nat} {i : EncInfo} (h : (e, i) ∈ t.encs) :
    (e, i) ∈ (index t).encsOf.getD i.cb [] := by
  show _ ∈ (group _).getD _ []
  rw [mem_group]; exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem encsAll_index {e : Nat} {i : EncInfo} (h : (e, i) ∈ t.encs) :
    i ∈ (index t).encsAll.getD e [] := by
  show _ ∈ (group _).getD _ []
  rw [mem_group]; exact h

theorem cbsOfQ_index {c : Nat} {ci : CBInfo} (h : (c, ci) ∈ t.cbs) (hq : ci.q ≠ 0) :
    (c, ci) ∈ (index t).cbsOfQ.getD ci.q [] := by
  show _ ∈ (group _).getD _ []
  rw [mem_group]
  refine List.mem_filterMap.mpr ⟨(c, ci), h, ?_⟩
  simp [hq]

theorem mem_cbsOfQ {q : Nat} {p : Nat × CBInfo} :
    p ∈ (index t).cbsOfQ.getD q [] ↔ p ∈ t.cbs ∧ p.2.q ≠ 0 ∧ p.2.q = q := by
  show _ ∈ (group _).getD _ [] ↔ _
  rw [mem_group]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨p', hp', h⟩
    by_cases hq : p'.2.q = 0
    · simp [hq] at h
    · simp only [show (p'.2.q == 0) = false by simp [hq], Bool.false_eq_true, ite_false,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp', hq, rfl⟩
  · rintro ⟨hp, hq, rfl⟩
    exact ⟨p, hp, by simp [hq]⟩

theorem enc_mem {e : Nat} {i : EncInfo} (h : i ∈ (t.enc e).toList) : (e, i) ∈ t.encs :=
  lookup_mem _ _ _ (by simpa [Trace.enc] using h)

theorem cb_mem {c : Nat} {ci : CBInfo} (h : ci ∈ (t.cb c).toList) : (c, ci) ∈ t.cbs :=
  lookup_mem _ _ _ (by simpa [Trace.cb] using h)

theorem hostEvSafeF_eq (c : Nat) (ci : CBInfo) (ev v hn : Nat) :
    hostEvSafeF (table t.cbs) (group (t.signals.map fun g => (g.ev, g)))
      (group (t.qSignals.map fun g => (g.ev, g)))
      (group (t.hostSig.map fun hs => (hs.ev, hs))) c ci ev v hn =
    hostEvSafe t c ci ev v hn := by
  have hmem : ∀ {α : Type} (l : List α) (f : α → Nat) (k : Nat) (x : α),
      x ∈ (group (l.map fun y => (f y, y))).getD k [] ↔ x ∈ l ∧ f x = k := by
    intro α l f k x
    rw [mem_group, List.mem_map]
    constructor
    · rintro ⟨y, hy, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨hf, rfl⟩ := he
      exact ⟨hy, hf⟩
    · rintro ⟨hx, hf⟩
      exact ⟨x, hx, by simp [hf]⟩
  have hiff : hostEvSafeF (table t.cbs) (group (t.signals.map fun g => (g.ev, g)))
      (group (t.qSignals.map fun g => (g.ev, g)))
      (group (t.hostSig.map fun hs => (hs.ev, hs))) c ci ev v hn = true ↔
      hostEvSafe t c ci ev v hn = true := by
    simp only [hostEvSafeF, hostEvSafe, Bool.and_eq_true, List.all_eq_true, hmem, table_get,
      Trace.cb]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨fun hs hsm => ?_, fun qs qsm => ?_⟩, fun g' gm => ?_⟩
      · by_cases he : hs.ev = ev
        · simpa [he] using h1 hs ⟨hsm, he⟩
        · simp [he]
      · by_cases he : qs.ev = ev
        · simpa [he] using h2 qs ⟨qsm, he⟩
        · simp [he]
      · by_cases he : g'.ev = ev
        · have h := h3 g' ⟨gm, he⟩
          cases hlu : List.lookup g'.cb t.cbs with
          | none => simpa [he, hlu] using h
          | some c' => cases hq1 : ci.queued <;> cases hq2 : c'.queued <;> simpa [he, hlu, hq1, hq2] using h
        · simp [he]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨fun hs ⟨hsm, he⟩ => ?_, fun qs ⟨qsm, he⟩ => ?_⟩, fun g' ⟨gm, he⟩ => ?_⟩
      · simpa [he] using h1 hs hsm
      · simpa [he] using h2 qs qsm
      · have h := h3 g' gm
        cases hlu : List.lookup g'.cb t.cbs with
        | none => simpa [he, hlu] using h
        | some c' => cases hq1 : ci.queued <;> cases hq2 : c'.queued <;> simpa [he, hlu, hq1, hq2] using h
  cases hL : hostEvSafeF (table t.cbs) (group (t.signals.map fun g => (g.ev, g)))
      (group (t.qSignals.map fun g => (g.ev, g)))
      (group (t.hostSig.map fun hs => (hs.ev, hs))) c ci ev v hn <;>
    cases hR : hostEvSafe t c ci ev v hn <;> simp_all

theorem encsBeforeF_eq (c n : Nat) :
    ((group (t.encs.map fun p => (p.2.cb, p))).getD c []).all (fun p => decide (p.2.n < n)) =
    t.encs.all (fun p => p.2.cb != c || decide (p.2.n < n)) := by
  have hiff :
      ((group (t.encs.map fun p => (p.2.cb, p))).getD c []).all (fun p => decide (p.2.n < n)) = true ↔
      t.encs.all (fun p => p.2.cb != c || decide (p.2.n < n)) = true := by
    simp only [List.all_eq_true, mem_group, List.mem_map, Prod.mk.injEq,
      Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    constructor
    · intro h p hp
      by_cases hcb : p.2.cb = c
      · exact Or.inr (h p ⟨p, hp, hcb, rfl⟩)
      · exact Or.inl hcb
    · rintro h p ⟨p', hp', hcb, rfl⟩
      rcases h p' hp' with hne | hlt
      · exact absurd hcb hne
      · exact hlt
  cases hL : ((group (t.encs.map fun p => (p.2.cb, p))).getD c []).all (fun p => decide (p.2.n < n)) <;>
    cases hR : t.encs.all (fun p => p.2.cb != c || decide (p.2.n < n)) <;> simp_all

theorem hostList_mem {c x : Nat} (h : x ∈ hostTimes t c) : (c, x) ∈ hostList t := by
  unfold hostTimes at h
  unfold hostList
  rcases List.mem_append.mp h with h | h
  · apply List.mem_append_left; apply List.mem_append_left
    cases hc : t.cb c with
    | none => rw [hc] at h; simp at h
    | some ci =>
      rw [hc] at h
      have hci := cb_mem t (c := c) (ci := ci) (by rw [hc]; simp)
      cases hh : ci.host with
      | none => simp [hh] at h
      | some y =>
        simp [hh] at h; subst h
        exact List.mem_filterMap.mpr ⟨(c, ci), hci, by simp [hh]⟩
  · simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hv, ⟨hm, ⟨g, hg, ⟨⟨⟨⟨⟨⟨hgc, hgv0⟩, hencs⟩, hcm⟩, hge⟩, hgv⟩, hgn⟩⟩ | ⟨g, hg, hq⟩⟩, rfl⟩ := h
    · apply List.mem_append_left; apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨hv, hm, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · rw [mem_group, ← hge]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hostEvSafeF_eq, encsBeforeF_eq]
        rw [table_get, hgc]
        exact ⟨⟨⟨⟨hgv0, hencs⟩, hcm⟩, hgv⟩, hgn⟩
      · rw [hgc]
    · apply List.mem_append_right
      cases hc : t.cb c with
      | none => rw [hc] at hq; cases hq
      | some ci =>
        rw [hc] at hq
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hq
        obtain ⟨⟨⟨⟨⟨⟨⟨hq0, hqg⟩, hcm⟩, hsafe⟩, hge⟩, hgv0⟩, hgv⟩, hgn⟩ := hq
        have hci := cb_mem t (c := c) (ci := ci) (by rw [hc]; simp)
        refine List.mem_flatMap.mpr ⟨hv, hm, List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨?_, ?_⟩,
          List.mem_map.mpr ⟨(c, ci), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩⟩⟩
        · rw [mem_group, ← hge]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
        · simp [hgv0, hgv, hgn]
        · rw [mem_group, ← hqg]
          exact List.mem_filterMap.mpr ⟨(c, ci), hci, by simp [hq0]⟩
        · simp only [Bool.and_eq_true, hostEvSafeF_eq]
          exact ⟨hcm, hsafe⟩

theorem host_index {c x : Nat} (h : x ∈ hostTimes t c) : x ∈ (index t).host.getD c [] := by
  show _ ∈ (group _).getD _ []
  rw [mem_group]; exact hostList_mem t h

theorem lax_index {c x : Nat} (h : x ∈ laxTimes t c) : x ∈ (index t).lax.getD c [] := by
  show _ ∈ (group _).getD _ []
  rw [mem_group]
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (hostList_mem t h)
  · apply List.mem_append_right
    unfold doneTimes at h
    cases hc : t.cb c with
    | none => rw [hc] at h; simp at h
    | some ci =>
      rw [hc] at h
      have hci := cb_mem t (c := c) (ci := ci) (by rw [hc]; simp)
      cases hh : ci.complete with
      | none => simp [hh] at h
      | some y =>
        simp [hh] at h; subst h
        exact List.mem_filterMap.mpr ⟨(c, ci), hci, by simp [hh]⟩

end IndexLemmas

/-! ## Proofs: every `GE` edge is a path of `edgeList` -/

theorem least_congr {l l' : List Nat} (h : ∀ x, x ∈ l ↔ x ∈ l') (w : Nat) :
    least l w = least l' w := by
  cases h1 : least l w with
  | none =>
    cases h2 : least l' w with
    | none => rfl
    | some v' =>
      obtain ⟨hv, hwv, _⟩ := least_spec l' w v' h2
      obtain ⟨m, hm⟩ := least_exists l w v' ((h v').mpr hv) hwv
      rw [h1] at hm; cases hm
  | some v =>
    obtain ⟨hv, hwv, hmin⟩ := least_spec l w v h1
    obtain ⟨v', h2⟩ := least_exists l' w v ((h v).mp hv) hwv
    obtain ⟨hv', hwv', hmin'⟩ := least_spec l' w v' h2
    have : v = v' := Nat.le_antisymm (hmin v' ((h v').mpr hv') hwv') (hmin' v ((h v).mp hv) hwv)
    rw [h2, this]

theorem Star.head {β : Type} {r : β → β → Prop} {a b c : β} (h1 : r a b) (h2 : Star r b c) :
    Star r a c := by
  induction h2 with
  | refl => exact Star.single h1
  | tail _ hs ih => exact Star.tail ih hs

theorem Star.flip {β : Type} {r : β → β → Prop} {a b : β} (h : Star r a b) :
    Star (fun x y => r y x) b a := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih => exact Star.head hs ih

theorem Star.map {β γ : Type} {r : β → β → Prop} {s : γ → γ → Prop} (f : β → γ)
    (hf : ∀ x y, r x y → s (f x) (f y)) {a b : β} (h : Star r a b) : Star s (f a) (f b) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih => exact Star.tail ih (hf _ _ hs)

theorem Star.plus {β : Type} {r : β → β → Prop} {a b : β} (h : Star r a b) (hne : a ≠ b) :
    Plus r a b := by
  induction h with
  | refl => exact absurd rfl hne
  | tail hab hs ih =>
    rename_i x _
    by_cases hx : a = x
    · subst hx; exact Plus.single hs
    · exact Plus.tail (ih hx) hs

theorem Plus.star {β : Type} {r : β → β → Prop} {a b : β} (h : Plus r a b) : Star r a b := by
  induction h with
  | single hs => exact Star.single hs
  | tail _ hs ih => exact Star.tail ih hs

theorem Plus.head_star {β : Type} {r : β → β → Prop} {a c : β} (h : Plus r a c) :
    ∃ b, r a b ∧ Star r b c := by
  induction h with
  | single hs => exact ⟨_, hs, Star.refl _⟩
  | tail _ hs ih => obtain ⟨z, h1, h2⟩ := ih; exact ⟨z, h1, Star.tail h2 hs⟩

theorem Plus.of_head {β : Type} {r : β → β → Prop} {a b c : β} (h1 : r a b) (h2 : Star r b c) :
    Plus r a c := by
  induction h2 with
  | refl => exact Plus.single h1
  | tail _ hs ih => exact Plus.tail ih hs

/-- A path of a relation is a path of any relation that has a path for each of its steps. -/
theorem Plus.bind {β : Type} {r s : β → β → Prop} (hrs : ∀ x y, r x y → Plus s x y) {a b : β}
    (h : Plus r a b) : Plus s a b := by
  induction h with
  | single hs => exact hrs _ _ hs
  | tail _ hs ih => exact Plus.trans ih (hrs _ _ hs)

theorem Star.bind {β : Type} {r s : β → β → Prop} (hrs : ∀ x y, r x y → Plus s x y) {a b : β}
    (h : Star r a b) : Star s a b := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih => exact Star.trans ih (hrs _ _ hs).star

theorem chain_sub (a : Nat) : ∀ (l : List Nat) (p : Nat × Nat), p ∈ chain l → p ∈ chain (a :: l)
  | [], _, h => by simp [chain] at h
  | _ :: _, _, h => by unfold chain; exact List.mem_append_right _ h

theorem chain_lt : ∀ (l : List Nat) (q : Nat × Nat), q ∈ chain l → q.2 < q.1
  | [], _, h => by simp [chain] at h
  | [_], _, h => by simp [chain] at h
  | a :: b :: l, q, h => by
    unfold chain at h
    rcases List.mem_append.mp h with h | h
    · by_cases hab : a < b
      · simp [hab] at h; subst h; exact hab
      · simp [hab] at h
    · exact chain_lt (b :: l) q h

theorem chain_star : ∀ (l : List Nat), l.Pairwise (· ≤ ·) → ∀ x ∈ l, ∀ y ∈ l, y ≤ x →
    Star (fun a b => (a, b) ∈ chain l) x y
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | a :: l, hp, x, hx, y, hy, hyx => by
    have hp' := List.pairwise_cons.mp hp
    have mono : ∀ {p q : Nat}, Star (fun a b => (a, b) ∈ chain l) p q →
        Star (fun a' b => (a', b) ∈ chain (a :: l)) p q :=
      Star.mono fun _ _ h => chain_sub a l _ h
    by_cases hxa : x = a
    · have : y = x := by
        rcases List.mem_cons.mp hy with h | h
        · rw [h, hxa]
        · have := hp'.1 y h; omega
      rw [this]; exact Star.refl _
    have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left hxa
    by_cases hya : y = a
    · cases l with
      | nil => exact absurd hx' List.not_mem_nil
      | cons b l =>
        have hbx : b ≤ x := by
          rcases List.mem_cons.mp hx' with h | h
          · omega
          · exact (List.pairwise_cons.mp hp'.2).1 x h
        have h1 := mono (chain_star (b :: l) hp'.2 x hx' b List.mem_cons_self hbx)
        have hab : a ≤ b := hp'.1 b List.mem_cons_self
        rw [hya]
        by_cases hlt : a < b
        · exact Star.tail h1 (by unfold chain; simp [hlt])
        · have : b = a := Nat.le_antisymm (Nat.le_of_not_lt hlt) hab
          subst this; exact h1
    · exact mono (chain_star l hp'.2 x hx' y ((List.mem_cons.mp hy).resolve_left hya) hyx)

section EdgeLemmas
variable (t : Trace) (mw : Op → Nat → Bool)

theorem fence_mem {e1 e2 : Nat} (h : FenceE t e1 e2) :
    (Node.enc e1, Node.enc e2) ∈ fenceEdges t (index t) := by
  obtain ⟨hne, hsq, u, hu, w, hw, hus, hws, rfl, rfl, hf, hc⟩ := h
  unfold fenceEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, index_fenceOrd,
    index_sameQEnc]
  refine ⟨u, ⟨hu, by simp [hus]⟩, w, ⟨?_, hne, hsq, hc⟩, rfl⟩
  rw [mem_group, hf]
  exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simp [hws]⟩, rfl⟩

theorem signal_mem {e ev v : Nat} (h : ∃ g ∈ t.signals, g.ev = ev ∧ g.v = v ∧ EncBefore t e g.cb g.n) :
    (Node.enc e, Node.ev ev v) ∈ signalEdges t (index t) := by
  obtain ⟨g, hg, rfl, rfl, i, hi, hcb, hn⟩ := h
  unfold signalEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨g, hg, (e, i), ⟨?_, hn⟩, rfl⟩
  rw [← hcb]; exact encsOf_index t (enc_mem t hi)

theorem wait_mem {ev v e : Nat}
    (h : ∃ w ∈ t.waits, w.ev = ev ∧ least (vals t ev) w.v = some v ∧ EncAfter t e w.cb w.n) :
    (Node.ev ev v, Node.enc e) ∈ waitEdges t (index t) := by
  obtain ⟨w, hw, rfl, hl, i, hi, hcb, hn⟩ := h
  unfold waitEdges
  refine List.mem_flatMap.mpr ⟨w, hw, ?_⟩
  rw [least_congr (fun x => mem_index_vals t) w.v, hl]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨(e, i), ⟨?_, hn⟩, rfl⟩
  rw [← hcb]; exact encsOf_index t (enc_mem t hi)

theorem mlx_mem {bv : Bool} {e1 e2 : Nat} (h : MlxE t bv e1 e2) :
    (Node.enc e1, Node.enc e2) ∈ mlxEdges t bv := by
  obtain ⟨hne, m1, hm1, m2, hm2, hu1, hu2, hf, rfl, rfl, hrel⟩ := h
  unfold mlxEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨m2, ⟨hm2, by simp [hu2]⟩, m1, ⟨?_, hne, fun v hv w hw => ?_⟩, rfl⟩
  · rw [mem_group, ← hf]; exact List.mem_map.mpr ⟨m1, List.mem_filter.mpr ⟨hm1, hu1⟩, rfl⟩
  · have hr := hrel v hv w hw
    unfold Releases at hr ⊢
    rcases hr with hr | ⟨hb, hr⟩
    · exact Or.inl hr
    · refine Or.inr ⟨hb, ?_⟩
      rw [← hr]
      apply least_congr
      intro x
      rw [mem_group]
      simp only [updVals, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff,
        Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro h
        obtain ⟨m, ⟨hm, hu⟩, y, hy, hmf, hyx⟩ := h
        exact ⟨m, ⟨hm, hu, hmf⟩, hyx ▸ hy⟩
      · intro h
        obtain ⟨m, ⟨hm, hu, hmf⟩, hy⟩ := h
        exact ⟨m, ⟨hm, hu⟩, x, hy, hmf, rfl⟩

theorem qSignal_mem {e ev v : Nat} (h : ∃ g ∈ t.qSignals, g.ev = ev ∧ g.v = v ∧ EncBeforeQ t e g.q g.n) :
    (Node.enc e, Node.ev ev v) ∈ qSignalEdges t (index t) := by
  obtain ⟨g, hg, rfl, rfl, hq0, i, hi, c, hc, hcq, k, hk, hlt⟩ := h
  have hk' : c.commit = some k := by simpa using hk
  unfold qSignalEdges
  refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
  rw [show (g.q == 0) = false by simp [hq0]]
  simp only [Bool.false_eq_true, ite_false]
  refine List.mem_flatMap.mpr ⟨(i.cb, c), List.mem_filter.mpr ⟨?_, by simp [hk', hlt]⟩,
    List.mem_map.mpr ⟨(e, i), encsOf_index t (enc_mem t hi), rfl⟩⟩
  rw [← hcq]; exact cbsOfQ_index t (cb_mem t hc) (by rw [hcq]; exact hq0)

theorem qWait_mem {ev v e : Nat}
    (h : ∃ w ∈ t.qWaits, w.ev = ev ∧ least (vals t ev) w.v = some v ∧ EncAfterQ t e w.q w.n) :
    (Node.ev ev v, Node.enc e) ∈ qWaitEdges t (index t) := by
  obtain ⟨w, hw, rfl, hl, hq0, i, hi, c, hc, hcq, k, hk, hlt⟩ := h
  have hk' : c.commit = some k := by simpa using hk
  unfold qWaitEdges
  refine List.mem_flatMap.mpr ⟨w, hw, ?_⟩
  rw [show (w.q == 0) = false by simp [hq0]]
  simp only [Bool.false_eq_true, ite_false]
  rw [least_congr (fun x => mem_index_vals t) w.v, hl]
  refine List.mem_flatMap.mpr ⟨(i.cb, c), List.mem_filter.mpr ⟨?_, by simp [hk', hlt]⟩,
    List.mem_map.mpr ⟨(e, i), encsOf_index t (enc_mem t hi), rfl⟩⟩
  rw [← hcq]; exact cbsOfQ_index t (cb_mem t hc) (by rw [hcq]; exact hq0)

theorem step_enc_mem {s e : Nat} (h : CommittedAt t e s) :
    (Node.step s, Node.enc e) ∈ stepEdges t (index t) := by
  obtain ⟨i, hi, c, hc, hs⟩ := h
  unfold stepEdges
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨(i.cb, c), cb_mem t hc, ?_⟩
  simp only [hs]
  exact List.mem_map.mpr ⟨(e, i), encsOf_index t (enc_mem t hi), rfl⟩

theorem step_ev_mem {s ev v : Nat} (h : StepEv t s ev v) :
    (Node.step s, Node.ev ev v) ∈ stepEdges t (index t) := by
  unfold stepEdges
  rcases h with ⟨g, hg, rfl, rfl, c, hc, hs⟩ | ⟨h, hh, rfl, rfl, rfl⟩ | ⟨g, hg, rfl, rfl, rfl⟩
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_filterMap.mpr ⟨g, hg, ?_⟩
    have : t.cb g.cb = some c := by simpa using hc
    simp [index_cb, this, hs]
  · apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨h, hh, rfl⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)

theorem value_star {ev v v' : Nat} (hv : v ∈ vals t ev) (hv' : v' ∈ vals t ev) (hlt : v' < v) :
    Plus (fun x y => (x, y) ∈ valueEdges (index t)) (Node.ev ev v) (Node.ev ev v') := by
  have hm : (ev, v) ∈ _ := mem_group.mp ((mem_index_vals t).mpr hv)
  have hg := group_toList hm
  let srt := ((index t).vals.getD ev []).mergeSort fun a b => decide (a ≤ b)
  have hp : srt.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) ((index t).vals.getD ev [])
    simpa using this
  have h1 : v ∈ srt := List.mem_mergeSort.mpr ((mem_index_vals t).mpr hv)
  have h2 : v' ∈ srt := List.mem_mergeSort.mpr ((mem_index_vals t).mpr hv')
  have hs := chain_star srt hp v h1 v' h2 (Nat.le_of_lt hlt)
  have hs' := Star.map (s := fun x y => (x, y) ∈ valueEdges (index t)) (Node.ev ev) (fun x y hxy => by
    unfold valueEdges
    exact List.mem_flatMap.mpr ⟨_, hg, List.mem_map.mpr ⟨(x, y), hxy, rfl⟩⟩) hs
  exact hs'.plus (by intro h; cases h; omega)

end EdgeLemmas

/-! ## Proofs: the tracked-resource sweep -/

section Sweep
variable (W : Op → Bool) (k : Op → Nat)

/-- What `sweep` carries after the prefix `P`: the last writer of `P` (`lw`), and among `rs`
every reader of `P` after all of `P`'s writers. -/
def SInv (P : List Op) (lw : Option Op) (rs : List Op) : Prop :=
  (match lw with
   | none => ∀ w ∈ P, W w = false
   | some w0 => w0 ∈ P ∧ W w0 = true ∧ ∀ w ∈ P, W w = true → k w ≤ k w0) ∧
  ∀ r ∈ P, W r = false → (∀ w ∈ P, W w = true → k w < k r) → r ∈ rs

theorem pairwise_inj : ∀ {L : List Op}, L.Pairwise (fun x y => k x < k y) →
    ∀ {x y : Op}, x ∈ L → y ∈ L → k x = k y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: L, hp, x, y, hx, hy, hk => by
    have hp' := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · rw [hx, hy]
    · have := hp'.1 y hy; rw [hx] at hk; omega
    · have := hp'.1 x hx; rw [hy] at hk; omega
    · exact pairwise_inj hp'.2 hx hy hk

theorem strictB_pairwise : ∀ l : List Op, strictB k l = true → l.Pairwise (fun x y => k x < k y)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [strictB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictB_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with hc | hc
    · rw [hc]; exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hc)

/-- **The sweep finds every tracked edge** of a list sorted by `k`: the edge from the last
writer before `o` to `o`, and, for a writer `o`, from every reader after that writer to `o`. -/
theorem sweep_complete : ∀ (S P : List Op) (lw : Option Op) (rs : List Op), SInv W k P lw rs →
    (P ++ S).Pairwise (fun x y => k x < k y) → ∀ o ∈ S,
    (∀ w ∈ P ++ S, W w = true → k w < k o →
      (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' ≤ k w) →
      (Node.enc w.enc, Node.enc o.enc) ∈ sweep W S lw rs) ∧
    (W o = true → ∀ r ∈ P ++ S, W r = false → k r < k o →
      (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' < k r) →
      (Node.enc r.enc, Node.enc o.enc) ∈ sweep W S lw rs)
  | [], _, _, _, _, _, o, ho => absurd ho List.not_mem_nil
  | x :: S, P, lw, rs, hinv, hp, o, ho => by
    obtain ⟨hpP, hpS, hPS⟩ := List.pairwise_append.mp hp
    have hxS := List.pairwise_cons.mp hpS
    have inP : ∀ z ∈ P ++ x :: S, k z < k x → z ∈ P := by
      intro z hz hlt
      rcases List.mem_append.mp hz with hz | hz
      · exact hz
      · rcases List.mem_cons.mp hz with hz | hz
        · rw [hz] at hlt; omega
        · have := hxS.1 z hz; omega
    by_cases hox : o = x
    · subst hox
      constructor
      · intro w hw hW hlt hmax
        have hwP := inP w hw hlt
        unfold sweep
        apply List.mem_append_left
        refine List.mem_map.mpr ⟨w, List.mem_append_left _ ?_, rfl⟩
        obtain ⟨hlw, _⟩ := hinv
        cases lw with
        | none => exact absurd (hlw w hwP) (by simp [hW])
        | some w0 =>
          obtain ⟨h0P, h0W, h0max⟩ := hlw
          have h1 := h0max w hwP hW
          have h2 := hmax w0 (List.mem_append_left _ h0P) h0W (hPS w0 h0P o List.mem_cons_self)
          have : w = w0 := pairwise_inj k hpP hwP h0P (Nat.le_antisymm h1 h2)
          subst this; simp
      · intro hWo r hr hWr hlt hafter
        have hrP := inP r hr hlt
        have hrs := hinv.2 r hrP hWr fun w hw hW =>
          hafter w (List.mem_append_left _ hw) hW (hPS w hw o List.mem_cons_self)
        unfold sweep
        apply List.mem_append_left
        refine List.mem_map.mpr ⟨r, List.mem_append_right _ ?_, rfl⟩
        simp [hWo, hrs]
    have ho' : o ∈ S := (List.mem_cons.mp ho).resolve_left hox
    have heq : P ++ [x] ++ S = P ++ x :: S := by simp
    have hp' : (P ++ [x] ++ S).Pairwise (fun x y => k x < k y) := by rw [heq]; exact hp
    have hxP : ∀ w ∈ P, k w < k x := fun w hw => hPS w hw x List.mem_cons_self
    cases hWx : W x
    · have hinv' : SInv W k (P ++ [x]) lw (x :: rs) := by
        obtain ⟨hlw, hrs⟩ := hinv
        refine ⟨?_, ?_⟩
        · cases lw with
          | none =>
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hlw w hw
            · rw [List.mem_singleton.mp hw]; exact hWx
          | some w0 =>
            obtain ⟨h0P, h0W, h0max⟩ := hlw
            refine ⟨List.mem_append_left _ h0P, h0W, fun w hw hW => ?_⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact h0max w hw hW
            · rw [List.mem_singleton.mp hw, hWx] at hW; cases hW
        · intro r hr hWr hafter
          rcases List.mem_append.mp hr with hr | hr
          · exact List.mem_cons_of_mem _
              (hrs r hr hWr fun w hw hW => hafter w (List.mem_append_left _ hw) hW)
          · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self
      have ih := sweep_complete S (P ++ [x]) lw (x :: rs) hinv' hp' o ho'
      rw [heq] at ih
      have hsub : ∀ e, e ∈ sweep W S lw (x :: rs) → e ∈ sweep W (x :: S) lw rs := by
        intro e he; unfold sweep; simp only [hWx]; exact List.mem_append_right _ he
      exact ⟨fun w hw hW hlt hmax => hsub _ (ih.1 w hw hW hlt hmax),
        fun hWo r hr hWr hlt h => hsub _ (ih.2 hWo r hr hWr hlt h)⟩
    · have hinv' : SInv W k (P ++ [x]) (some x) [] := by
        refine ⟨⟨List.mem_append_right _ List.mem_cons_self, hWx, fun w hw _ => ?_⟩, ?_⟩
        · rcases List.mem_append.mp hw with hw | hw
          · exact Nat.le_of_lt (hxP w hw)
          · rw [List.mem_singleton.mp hw]; exact Nat.le_refl _
        · intro r hr hWr hafter
          have := hafter x (List.mem_append_right _ List.mem_cons_self) hWx
          rcases List.mem_append.mp hr with hr | hr
          · have := hxP r hr; omega
          · rw [List.mem_singleton.mp hr, hWx] at hWr; cases hWr
      have ih := sweep_complete S (P ++ [x]) (some x) [] hinv' hp' o ho'
      rw [heq] at ih
      have hsub : ∀ e, e ∈ sweep W S (some x) [] → e ∈ sweep W (x :: S) lw rs := by
        intro e he; unfold sweep; simp only [hWx, ite_true]; exact List.mem_append_right _ he
      exact ⟨fun w hw hW hlt hmax => hsub _ (ih.1 w hw hW hlt hmax),
        fun hWo r hr hWr hlt h => hsub _ (ih.2 hWo r hr hWr hlt h)⟩

end Sweep

section Tracked
variable (t : Trace) (mw : Op → Nat → Bool)

theorem mem_tgroup {q u : Nat} {o : Op} :
    o ∈ (group (t.ops.flatMap fun o => o.bufs.flatMap fun u =>
      ((index t).useQ t o u).map fun q => ((q, u), o))).getD (q, u) [] ↔ TUse t o u q := by
  rw [mem_group]
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, index_useQ]
  constructor
  · rintro ⟨o', ho', u', _, q', hq', ⟨hq, hu⟩, ho⟩
    subst hq hu ho; exact ⟨ho', hq'⟩
  · rintro ⟨ho, hq⟩
    exact ⟨o, ho, u, mem_bufs_of_useQ t hq, q, hq, ⟨rfl, rfl⟩, rfl⟩

theorem tracked_mem (hok : trackedOk t (index t) = true) {e1 e2 : Nat} (h : TrackedE t mw e1 e2) :
    (Node.enc e1, Node.enc e2) ∈ trackedEdges t mw (index t) := by
  obtain ⟨_, o, ho, rfl, u, _, q, hq, hcase⟩ := h
  have hoT : TUse t o u q := ⟨ho, hq⟩
  let L := (group (t.ops.flatMap fun o => o.bufs.flatMap fun u =>
      ((index t).useQ t o u).map fun q => ((q, u), o))).getD (q, u) []
  let S := L.mergeSort fun a b => decide ((index t).tkey a ≤ (index t).tkey b)
  have hS : ∀ o', o' ∈ S ↔ TUse t o' u q := fun o' => List.mem_mergeSort.trans (mem_tgroup t)
  have hmem : ((q, u), S) ∈ tgroups t (index t) := by
    unfold tgroups
    exact List.mem_map.mpr ⟨_, group_toList (mem_group.mp ((mem_tgroup t).mpr hoT)), rfl⟩
  have hpw : S.Pairwise (fun x y => (index t).tkey x < (index t).tkey y) := by
    apply strictB_pairwise
    unfold trackedOk at hok
    exact List.all_eq_true.mp hok _ hmem
  have hin : ∀ {e : Node × Node}, e ∈ sweep (fun o => mw o u) S none [] →
      e ∈ trackedEdges t mw (index t) := fun he =>
    List.mem_flatMap.mpr ⟨_, hmem, he⟩
  have hsw := sweep_complete (fun o => mw o u) (index t).tkey S [] none [] ⟨fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩ (by simpa using hpw) o ((hS o).mpr hoT)
  simp only [List.nil_append, index_tkey] at hsw
  rcases hcase with ⟨w, _, ⟨hwT, hwW, hlt, hmax⟩, rfl⟩ | ⟨hoW, r, _, hrT, hrW, hlt, rfl, hafter⟩
  · exact hin (hsw.1 w ((hS w).mpr hwT) hwW hlt fun w' hw' hW' hlt' =>
      hmax w' ((hS w').mp hw').1 ((hS w').mp hw') hW' hlt')
  · exact hin (hsw.2 hoW r ((hS r).mpr hrT) hrW hlt fun w' hw' hW' hlt' =>
      hafter w' ((hS w').mp hw').1 ((hS w').mp hw') hW' hlt')

/-- **Every `GE` edge is a path of `edgeList`.** -/
theorem ge_plus (hok : trackedOk t (index t) = true) {bv : Bool} :
    ∀ {x y : Node}, GE t mw bv x y → Plus (fun a b => (a, b) ∈ edgeList t mw (index t) bv) x y := by
  have one : ∀ {x y : Node}, x ≠ y → (x, y) ∈ fenceEdges t (index t) ++ trackedEdges t mw (index t) ++
      mlxEdges t bv ++ signalEdges t (index t) ++ qSignalEdges t (index t) ++
      (if bv then valueEdges (index t) else []) ++ waitEdges t (index t) ++ qWaitEdges t (index t) ++
      stepEdges t (index t) → (x, y) ∈ edgeList t mw (index t) bv := by
    intro x y hne h
    unfold edgeList
    exact List.mem_filter.mpr ⟨h, by simpa using hne⟩
  intro x y h
  cases x <;> cases y <;> simp only [GE] at h
  case enc.enc e1 e2 =>
    have hne : Node.enc e1 ≠ Node.enc e2 := by
      intro he; cases he
      rcases h with h | h | h
      · exact h.1 rfl
      · exact h.1 rfl
      · exact h.1 rfl
    apply Plus.single; apply one hne
    rcases h with h | h | h
    · simp [fence_mem t h]
    · simp [tracked_mem t mw hok h]
    · simp [mlx_mem t h]
  case enc.ev =>
    rcases h with h | h
    · exact Plus.single (one (by simp) (by simp [signal_mem t h]))
    · exact Plus.single (one (by simp) (by simp [qSignal_mem t h]))
  case ev.ev ev v ev' v' =>
    obtain ⟨hb, rfl, hlt, hv, hv'⟩ := h
    subst hb
    refine Plus.bind (fun a b hab => Plus.single (one ?_ (by simp [hab]))) (value_star t hv hv' hlt)
    intro he; subst he
    have hab' := hab
    simp only [valueEdges, List.mem_flatMap, List.mem_map] at hab'
    obtain ⟨p, _, q, hq, hqe⟩ := hab'
    have := chain_lt _ q hq
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ hqe
    rw [← h2] at h1
    have : q.1 = q.2 := by injection h1
    omega
  case ev.enc =>
    rcases h with h | h
    · exact Plus.single (one (by simp) (by simp [wait_mem t h]))
    · exact Plus.single (one (by simp) (by simp [qWait_mem t h]))
  case step.enc => exact Plus.single (one (by simp) (by simp [step_enc_mem t h]))
  case step.ev => exact Plus.single (one (by simp) (by simp [step_ev_mem t h]))

end Tracked

/-! ## Proofs: the searches and the verdict -/

section Search

theorem closed_star {adj : HashMap Node (List Node)} {s : HashSet Node} (hc : closedB adj s = true)
    {x y : Node} (hx : s.contains x = true) (h : Star (fun a b => b ∈ adj.getD a []) x y) :
    s.contains y = true := by
  induction h with
  | refl => exact hx
  | tail _ hab ih =>
    unfold closedB at hc
    have h1 := List.all_eq_true.mp hc _ (HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp ih))
    exact List.all_eq_true.mp h1 _ hab

theorem reach_ok {adj : HashMap Node (List Node)} {fuel : Nat} {start : List Node} {s : HashSet Node}
    (h : reach adj fuel start = .ok s) : closedB adj s = true ∧ ∀ y ∈ start, s.contains y = true := by
  unfold reach at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    exact hc
  · cases h

theorem le_stepMax (k : Nat) : ∀ (l : List Node) (m : Nat),
    m ≤ l.foldl (fun m x => match x with | .step k => max m k | _ => m) m ∧
    (Node.step k ∈ l → k ≤ l.foldl (fun m x => match x with | .step k => max m k | _ => m) m)
  | [], m => ⟨Nat.le_refl _, fun h => absurd h List.not_mem_nil⟩
  | x :: l, m => by
    rw [List.foldl_cons]
    have ih := le_stepMax k l
    refine ⟨Nat.le_trans ?_ (ih _).1, fun h => ?_⟩
    · cases x <;> simp [Nat.le_max_left]
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact Nat.le_trans (Nat.le_max_right _ _) (ih _).1
      · exact (ih _).2 h

end Search

section Verdict
variable (t : Trace) (mw : Op → Nat → Bool)

theorem graph_succ {bv : Bool} {x y : Node} (h : (x, y) ∈ edgeList t mw (index t) bv) :
    y ∈ (graph t mw (index t) bv).succ.getD x [] := by
  unfold graph; dsimp only
  exact mem_group.mpr h

theorem graph_pred {bv : Bool} {x y : Node} (h : (x, y) ∈ edgeList t mw (index t) bv) :
    x ∈ (graph t mw (index t) bv).pred.getD y [] := by
  unfold graph; dsimp only
  rw [mem_group]; exact List.mem_map.mpr ⟨(x, y), h, rfl⟩

theorem ge_succ (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node}
    (h : GE t mw bv x y) : Plus (fun a b => b ∈ (graph t mw (index t) bv).succ.getD a []) x y :=
  Plus.bind (fun _ _ hab => Plus.single (graph_succ t mw hab)) (ge_plus t mw hok h)

theorem ge_pred (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node}
    (h : GE t mw bv x y) : Plus (fun a b => a ∈ (graph t mw (index t) bv).pred.getD b []) x y :=
  Plus.bind (fun _ _ hab => Plus.single (graph_pred t mw hab)) (ge_plus t mw hok h)

/-- A checked forward search from the successors of `x` holds everything a path from `x` reaches. -/
theorem reach_fwd (hok : trackedOk t (index t) = true) {bv : Bool} {x : Node} {F : HashSet Node}
    (h : reach (graph t mw (index t) bv).succ (graph t mw (index t) bv).fuel
      ((graph t mw (index t) bv).succ.getD x []) = .ok F) :
    ∀ y, Plus (GE t mw bv) x y → F.contains y = true := by
  intro y hy
  obtain ⟨hc, hs⟩ := reach_ok h
  obtain ⟨z, hz, hzy⟩ := (Plus.bind (fun _ _ h => ge_succ t mw hok h) hy).head_star
  exact closed_star hc (hs z hz) hzy

/-- A checked backward search from `x` holds everything that reaches `x`. -/
theorem reach_bwd (hok : trackedOk t (index t) = true) {bv : Bool} {x : Node} {B : HashSet Node}
    (h : reach (graph t mw (index t) bv).pred (graph t mw (index t) bv).fuel [x] = .ok B) :
    ∀ y, Star (GE t mw bv) y x → B.contains y = true := by
  intro y hy
  obtain ⟨hc, hs⟩ := reach_ok h
  exact closed_star hc (hs x List.mem_cons_self) (Star.bind (fun _ _ h => ge_pred t mw hok h) hy).flip

theorem reachF_of {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm c → x ∈ tm'.getD c []) {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, Plus (GE t mw bv) (.enc a.enc) y → F.contains y = true)
    (hB : ∀ x, Star (GE t mw bv) x (.enc b.enc) → B.contains x = true)
    (h : ReachR t mw (Star (GE t mw bv)) bv tm a b) : reachF (index t) tm' F B a b = true := by
  unfold reachF
  rcases h with ⟨z, _, hz, hzb⟩ | ⟨x, _, hax, i, hi, hcb, hh, hhm, hcase⟩
  · simp [hF _ (Plus.of_head hz hzb)]
  · apply Bool.or_eq_true_iff.mpr; right
    rw [List.any_eq_true]
    refine ⟨x, ?_, ?_⟩
    · rcases Star.head_cases hax with he | ⟨w, hw, hwx⟩
      · cases he; exact List.mem_cons_self
      · have hc := hF _ (Plus.of_head hw hwx)
        apply List.mem_cons_of_mem
        simp only [encsIn, List.mem_filterMap]
        exact ⟨_, HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp hc), rfl⟩
    · have hie : t.enc x = some i := by simpa using hi
      unfold hopF
      rw [index_enc, hie]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]
      refine ⟨hcb, hh, htm _ _ hhm, ?_⟩
      rcases hcase with ⟨c, hc, k, hk, hlt⟩ | ⟨s, _, hlt, hs⟩
      · left
        have hc' : t.cb b.cb = some c := by simpa using hc
        have hk' : c.commit = some k := by simpa using hk
        rw [index_cb, hc']
        simp [hk', hlt]
      · right
        have hB' := hB _ hs
        have := (le_stepMax s B.toList 0).2 (HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp hB'))
        unfold stepMax; omega

theorem mayF_of {B : HashSet Node} {a b : Op}
    (hB : ∀ x, Star (GE t mw false) x (.enc a.enc) → B.contains x = true)
    (h : MayReachR t (Star (GE t mw false)) b a) : mayF (index t) B b = true := by
  unfold mayF
  rw [List.any_eq_true]
  rcases h with ⟨ib, hib, p, hp, hle, hpa⟩ | ⟨s, _, hlt, hs⟩
  · refine ⟨_, HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp (hB _ hpa)), ?_⟩
    have hb : t.enc b.enc = some ib := by simpa using hib
    simp only [index_enc, hb, List.any_eq_true, decide_eq_true_eq]
    exact ⟨p.2, encsAll_index t hp, hle⟩
  · refine ⟨_, HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp (hB _ hs)), ?_⟩
    simp [hlt]

theorem m4OrdF_of {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm c → x ∈ tm'.getD c []) {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, Plus (GE t mw bv) (.enc a.enc) y → F.contains y = true)
    (hB : ∀ x, Star (GE t mw bv) x (.enc b.enc) → B.contains x = true)
    (h : M4Ord t mw (Star (GE t mw bv)) bv tm a b) : m4OrdF t (index t) tm' F B a b = true := by
  obtain ⟨hc, hne, hbody⟩ := h
  unfold m4OrdF
  simp only [hc, Bool.and_eq_true, bne_iff_ne, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  refine ⟨hne, ?_⟩
  rcases hbody with hd | ⟨em, hem, hneb, ⟨hout, hr⟩ | ⟨hout, ⟨i, hi, hcb, hh, hhm, hcase⟩⟩⟩ |
      ⟨em, hem, hnea, ⟨z, _, hz, hze⟩, hin⟩
  · exact Or.inl (Or.inl hd)
  · exact Or.inl (Or.inr ⟨em, hem, hneb, Or.inl ⟨hout, hB _ hr⟩⟩)
  · refine Or.inl (Or.inr ⟨em, hem, hneb, Or.inr ⟨hout, ?_⟩⟩)
    have hie : t.enc em = some i := by simpa using hi
    unfold hopF
    rw [index_enc, hie]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    refine ⟨hcb, hh, htm _ _ hhm, ?_⟩
    rcases hcase with ⟨c, hc', k, hk, hlt⟩ | ⟨s, _, hlt, hs⟩
    · left
      have hc'' : t.cb b.cb = some c := by simpa using hc'
      have hk' : c.commit = some k := by simpa using hk
      rw [index_cb, hc'']; simp [hk', hlt]
    · right
      have hB' := hB _ hs
      have := (le_stepMax s B.toList 0).2 (HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp hB'))
      unfold stepMax; omega
  · exact Or.inr ⟨em, hem, ⟨hnea, hF _ (Plus.of_head hz hze)⟩, hin⟩

/-- **Zero false positives for the fast verdict.** When `verdictFast` (on the trace's tables and
graphs, after `trackedOk`) says "unordered", so does `CmdOrder.verdict`; then `definite_sound`
says no chain of synchronisation orders the pair. -/
theorem verdictFast_sound (hok : trackedOk t (index t) = true) {a b : Op} {u : Nat}
    (h : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u =
      .ok .unordered) :
    verdict t mw a b u = .unordered := by
  unfold verdictFast at h
  dsimp only at h
  split at h
  · cases h
  rename_i hsc
  split at h
  · rename_i ft bt ff bf hft hbt hff hbf
    have hpick := Except.ok.inj h
    unfold pick at hpick
    split at hpick
    · cases hpick
    rename_i ho
    split at hpick
    · cases hpick
    rename_i hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, not_or, not_and,
      Bool.not_eq_true', decide_eq_false_iff_not] at hsc ho hw
    have hFt := reach_fwd t mw hok hft
    have hBt := reach_bwd t mw hok hbt
    have hFf := reach_fwd t mw hok hff
    have hBf := reach_bwd t mw hok hbf
    have hmay : MayReachR t (Star (GE t mw false)) b a → mayF (index t) bf b = true :=
      mayF_of t mw hBf
    have host := fun c x (hx : x ∈ hostTimes t c) => host_index t hx
    have lax := fun c x (hx : x ∈ laxTimes t c) => lax_index t hx
    unfold verdict verdictR
    split
    · rename_i hc
      exfalso
      rcases hc with ((⟨he, hi⟩ | ⟨hne, hs | hr | hm4⟩) | (⟨hm, hr⟩ | hm4))
      · exact hsc.1 (by simpa using he) (decide_eq_true hi)
      · exact hsc.2 hne (decide_eq_true hs)
      · exact (ho.1.1 hne).1 (reachF_of t mw host hFt hBt hr)
      · exact (ho.1.1 hne).2 (m4OrdF_of t mw host hFt hBt hm4)
      · exact ho.1.2 (hmay hm) (reachF_of t mw host hFf hBf hr)
      · exact ho.2 (m4OrdF_of t mw host hFf hBf hm4)
    split
    · rename_i hc
      exfalso
      rcases hc with ⟨hne, hs, hr | hm4⟩ | (⟨hm, hr⟩ | hm4)
      · exact (hw.1.1 ⟨hne, hs⟩).1 (reachF_of t mw lax hFt hBt hr)
      · exact (hw.1.1 ⟨hne, hs⟩).2 (m4OrdF_of t mw lax hFt hBt hm4)
      · exact hw.1.2 (hmay hm) (reachF_of t mw lax hFf hBf hr)
      · exact hw.2 (m4OrdF_of t mw lax hFf hBf hm4)
    · rfl
  all_goals cases h

end Verdict

/-! ## Certified acyclicity and BFS cache proofs -/

section AcyclicAndCache

theorem rank_lt_of_plus {es : List (Node × Node)} {rank : HashMap Node Nat}
    (hc : checkAcyclicRank es rank = true) {x y : Node}
    (h : Plus (fun a b => (a, b) ∈ es) x y) :
    ∃ rx ry, rank[x]? = some rx ∧ rank[y]? = some ry ∧ rx < ry := by
  have hedge : ∀ a b, (a, b) ∈ es → ∃ ra rb, rank[a]? = some ra ∧ rank[b]? = some rb ∧ ra < rb := by
    intro a b hab
    have hall := List.all_eq_true.mp hc (a, b) hab
    dsimp only at hall
    cases ha : rank[a]? with
    | none => rw [ha] at hall; cases hall
    | some ra =>
      cases hb : rank[b]? with
      | none => rw [ha, hb] at hall; cases hall
      | some rb =>
        rw [ha, hb] at hall
        exact ⟨ra, rb, rfl, rfl, decide_eq_true_eq.mp hall⟩
  induction h with
  | single hab => exact hedge _ _ hab
  | tail _ hbc ih =>
    obtain ⟨ra, rb, hra, hrb, h1⟩ := ih
    obtain ⟨rb', rc, hrb', hrc, h2⟩ := hedge _ _ hbc
    rw [hrb] at hrb'; cases hrb'
    exact ⟨ra, rc, hra, hrc, Nat.lt_trans h1 h2⟩

/-- **Certified DAG acyclicity for `GE t mw false`.** When `checkAcyclicRank` accepts a rank
assignment on `edgeList t mw (index t) false` (and `trackedOk` holds), `GE t mw false` has no
cycles of any length. -/
theorem acyclic_of_acyclicB (t : Trace) (mw : Op → Nat → Bool)
    (hok : trackedOk t (index t) = true) (h : acyclicB t mw (index t) = true) :
    ∀ x, ¬ Plus (GE t mw false) x x := by
  intro x hloop
  have hpath : Plus (fun a b => (a, b) ∈ edgeList t mw (index t) false) x x :=
    Plus.bind (fun _ _ he => ge_plus t mw hok he) hloop
  obtain ⟨rx, rx', h1, h2, hlt⟩ := rank_lt_of_plus h hpath
  rw [h1] at h2; cases h2
  exact Nat.lt_irrefl rx hlt

theorem graph_acyclic_eq (t : Trace) (mw : Op → Nat → Bool) (ix : Index) :
    (graph t mw ix false).acyclic = acyclicB t mw ix := rfl

/-- **O(1) dual-rank non-reachability on `es`.** If `dr` is certified by `checkDualRank es dr`
and `dualRankUnreachable dr u v = true`, then no non-empty path from `u` to `v` exists in `es`. -/
theorem dualRank_not_plus {es : List (Node × Node)} {dr : DualRank} {u v : Node}
    (hc : checkDualRank es dr = true) (hu : dualRankUnreachable dr u v = true) :
    ¬ Plus (fun a b => (a, b) ∈ es) u v := by
  unfold checkDualRank at hc
  simp only [Bool.and_eq_true] at hc
  unfold dualRankUnreachable at hu
  intro hpath
  rcases Bool.or_eq_true_iff.mp hu with h1 | h2
  · obtain ⟨ru, rv, hru, hrv, hlt⟩ := rank_lt_of_plus hc.1 hpath
    rw [hru, hrv] at h1
    have hle : rv ≤ ru := decide_eq_true_eq.mp h1
    omega
  · obtain ⟨ru, rv, hru, hrv, hlt⟩ := rank_lt_of_plus hc.2 hpath
    rw [hru, hrv] at h2
    have hle : rv ≤ ru := decide_eq_true_eq.mp h2
    omega

/-- **O(1) dual-rank non-reachability on `GE t mw bv`.** If `trackedOk` holds, `dr` is certified
for `edgeList t mw (index t) bv`, and `dualRankUnreachable dr u v = true`, then no non-empty path
from `u` to `v` exists in `GE t mw bv`. -/
theorem dualRank_not_ge_plus {t : Trace} {mw : Op → Nat → Bool} {bv : Bool}
    {dr : DualRank} {u v : Node}
    (hok : trackedOk t (index t) = true)
    (hc : checkDualRank (edgeList t mw (index t) bv) dr = true)
    (hu : dualRankUnreachable dr u v = true) :
    ¬ Plus (GE t mw bv) u v := by
  intro hpath
  exact dualRank_not_plus hc hu (Plus.bind (fun _ _ he => ge_plus t mw hok he) hpath)

/-- Every `dualRank` stored by `graph` passes `checkDualRank`. -/
theorem graph_dualRank_ok {t : Trace} {mw : Op → Nat → Bool} {ix : Index} {bv : Bool}
    {dr : DualRank} (h : (graph t mw ix bv).dualRank = some dr) :
    checkDualRank (edgeList t mw ix bv) dr = true := by
  unfold graph at h
  dsimp only at h
  split at h
  · rename_i hac1
    split at h
    · rename_i hac2
      cases h
      simp [checkDualRank, hac1, hac2]
    · cases h
  · cases h

theorem ReachCache.empty_ok (gt gf : Graph) : ReachCache.empty.Ok gt gf :=
  ⟨fun _ _ h => by simp [ReachCache.empty] at h,
   fun _ _ h => by simp [ReachCache.empty] at h,
   fun _ _ h => by simp [ReachCache.empty] at h,
   fun _ _ h => by simp [ReachCache.empty] at h⟩

theorem cachedMapReach_ok {adj : HashMap Node (List Node)} {fuel : Nat}
    {startOf : Nat → List Node} {e : Nat} {m : HashMap Nat (HashSet Node)}
    (hm : ∀ e' s, m[e']? = some s → reach adj fuel (startOf e') = .ok s) :
    (∀ s m', cachedMapReach adj fuel (startOf e) e m = .ok (s, m') →
      reach adj fuel (startOf e) = .ok s ∧
      ∀ e' s', m'[e']? = some s' → reach adj fuel (startOf e') = .ok s') ∧
    (∀ err, cachedMapReach adj fuel (startOf e) e m = .error err →
      reach adj fuel (startOf e) = .error err) := by
  unfold cachedMapReach
  cases hme : m[e]? with
  | some s0 =>
    constructor
    · intro s m' h
      cases h
      exact ⟨hm e s0 hme, hm⟩
    · intro err h; cases h
  | none =>
    cases hr : reach adj fuel (startOf e) with
    | error err0 =>
      constructor
      · intro s m' h; cases h
      · intro err h; cases h; rfl
    | ok s0 =>
      constructor
      · intro s m' h
        cases h
        refine ⟨rfl, fun e' s' he' => ?_⟩
        rw [HashMap.getElem?_insert] at he'
        by_cases heq : e = e'
        · subst heq; simp at he'; subst he'; exact hr
        · have hb : (e == e') = false := by simp [heq]
          rw [hb] at he'; exact hm e' s' he'
      · intro err h; cases h

/-- **Per-encoder BFS caching preserves `verdictFast` exactly and maintains `ReachCache.Ok`.** -/
theorem verdictFastCached_eq (t : Trace) (ix : Index) (gt gf : Graph)
    {c : ReachCache} (hc : c.Ok gt gf) (a b : Op) (u : Nat) :
    (verdictFastCached t ix gt gf c a b u).1 = verdictFast t ix gt gf a b u ∧
    (verdictFastCached t ix gt gf c a b u).2.Ok gt gf := by
  unfold verdictFastCached verdictFast
  dsimp only
  split
  · exact ⟨rfl, hc⟩
  · have h1 := cachedMapReach_ok (adj := gt.succ) (fuel := gt.fuel)
      (startOf := fun e => gt.succ.getD (.enc e) []) (e := a.enc) hc.1
    cases hf1 : cachedMapReach gt.succ gt.fuel (gt.succ.getD (.enc a.enc) []) a.enc c.fwdT with
    | error err =>
      rw [h1.2 err hf1]
      exact ⟨rfl, hc⟩
    | ok p1 =>
      obtain ⟨ft, fwdT'⟩ := p1
      obtain ⟨hr1, hm1⟩ := h1.1 ft fwdT' hf1
      rw [hr1]
      have hc1 : ({ c with fwdT := fwdT' } : ReachCache).Ok gt gf := ⟨hm1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
      have h2 := cachedMapReach_ok (adj := gt.pred) (fuel := gt.fuel)
        (startOf := fun e => [.enc e]) (e := b.enc) hc1.2.1
      cases hf2 : cachedMapReach gt.pred gt.fuel [.enc b.enc] b.enc c.bwdT with
      | error err =>
        rw [h2.2 err hf2]
        exact ⟨rfl, hc1⟩
      | ok p2 =>
        obtain ⟨bt, bwdT'⟩ := p2
        obtain ⟨hr2, hm2⟩ := h2.1 bt bwdT' hf2
        rw [hr2]
        have hc2 : ({ c with fwdT := fwdT', bwdT := bwdT' } : ReachCache).Ok gt gf :=
          ⟨hm1, hm2, hc.2.2.1, hc.2.2.2⟩
        have h3 := cachedMapReach_ok (adj := gf.succ) (fuel := gf.fuel)
          (startOf := fun e => gf.succ.getD (.enc e) []) (e := b.enc) hc2.2.2.1
        cases hf3 : cachedMapReach gf.succ gf.fuel (gf.succ.getD (.enc b.enc) []) b.enc c.fwdF with
        | error err =>
          rw [h3.2 err hf3]
          exact ⟨rfl, hc2⟩
        | ok p3 =>
          obtain ⟨ff, fwdF'⟩ := p3
          obtain ⟨hr3, hm3⟩ := h3.1 ff fwdF' hf3
          rw [hr3]
          have hc3 : ({ c with fwdT := fwdT', bwdT := bwdT', fwdF := fwdF' } : ReachCache).Ok gt gf :=
            ⟨hm1, hm2, hm3, hc.2.2.2⟩
          have h4 := cachedMapReach_ok (adj := gf.pred) (fuel := gf.fuel)
            (startOf := fun e => [.enc e]) (e := a.enc) hc3.2.2.2
          cases hf4 : cachedMapReach gf.pred gf.fuel [.enc a.enc] a.enc c.bwdF with
          | error err =>
            rw [h4.2 err hf4]
            exact ⟨rfl, hc3⟩
          | ok p4 =>
            obtain ⟨bf, bwdF'⟩ := p4
            obtain ⟨hr4, hm4⟩ := h4.1 bf bwdF' hf4
            rw [hr4]
            exact ⟨rfl, ⟨hm1, hm2, hm3, hm4⟩⟩

end AcyclicAndCache

end AIRLean.CmdOrder
