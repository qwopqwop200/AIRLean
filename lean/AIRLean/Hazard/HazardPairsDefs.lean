import AIRLean.Hazard.CmdOrderExactDefs
import AIRLean.Hazard.HazardRules

namespace AIRLean.HazardPairs
open Std AIRLean.CmdOrder AIRLean.CmdOrder.Exact

/-- Observations per binding (`HazardBind.raceMode`): for operation `n` and buffer `u` a code,
`0` when `n` cannot access `u`, else `1` + `2` if it may write it (its declared access, Metal's
rule) + `4` if the AIR shows it only reads it (absent: `3`); the fence word of each MLX fence
kernel (`HazardBind.fenceOf`). -/
structure Obs where
  mode : HashMap (Nat × Nat) Nat
  fword : HashMap Nat Nat


def Obs.code (x : Obs) (o : Op) (u : Nat) : Nat := x.mode.getD (o.n, u) 3

def Obs.acc (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u != 0

def Obs.w (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u / 2 % 2 == 1

def Obs.r (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u / 4 % 2 == 1


/-- Encoder `b` is one or two edges after encoder `a`. -/
def hop2 (g : Graph) (a b : Nat) : Bool :=
  (g.succ.getD (.enc a) []).contains (.enc b) ||
    (g.succ.getD (.enc a) []).any fun z => (g.succ.getD z []).contains (.enc b)


/-- Each encoder of the list is one or two edges after the one before. -/
def chainOk (g : Graph) : List Nat → Bool
  | a :: b :: l => hop2 g a b && chainOk g (b :: l)
  | _ => true


/-- The least element (`none`: empty). -/
def minOf (l : List Nat) : Option Nat :=
  l.foldl (fun m x => some (match m with | some y => min x y | none => x)) none


/-- The chains, each encoder's place in them, and for every node `x` and chain `c` the
labels `lab x c = j + 1`: element `j` of chain `c` has a path to `x` (`0`: none known). -/
structure Oracle where
  chains : Array (List Nat)
  pos : HashMap Nat (Nat × Nat)
  lab : HashMap Node (Array Nat)
  hop : HashMap Node (Nat × Nat)
  last : HashMap Node Nat
  hubs : Array (HashSet Node × HashSet Node)


/-- Encoder `e` has a path to the node whose labels are `lb`. -/
def Oracle.reaches (O : Oracle) (lb : Array Nat) (e : Nat) : Bool :=
  match O.pos[e]? with
  | some (c, k) => decide (k < lb.getD c 0)
  | none => false


/-- Pointwise maximum. -/
def amax (a b : Array Nat) : Array Nat :=
  Array.ofFn (n := max a.size b.size) fun i => max (a.getD i 0) (b.getD i 0)


/-- `a` with entry `c` raised to at least `v`. -/
def bump (a : Array Nat) (c v : Nat) : Array Nat :=
  Array.ofFn (n := max a.size (c + 1)) fun i => if i.val = c then max (a.getD i 0) v else a.getD i 0


/-- One predecessor `y`'s contribution to a node's labels: its labels, and its own place. -/
def addPred (pos : HashMap Nat (Nat × Nat)) (L : HashMap Node (Array Nat)) (acc : Array Nat)
    (y : Node) : Array Nat :=
  let acc := amax acc (L.getD y #[])
  match y with
  | .enc e => match pos[e]? with
    | some (c, k) => bump acc c (k + 1)
    | none => acc
  | _ => acc


/-- One update of node `x`'s labels from its predecessors'. -/
def labStep (g : Graph) (pos : HashMap Nat (Nat × Nat)) (L : HashMap Node (Array Nat)) (x : Node) :
    HashMap Node (Array Nat) :=
  L.insert x ((g.pred.getD x []).foldl (addPred pos L) #[])


/-- Depth-first postorder of the nodes reachable from `roots` (iterative; `fuel` bounds the
steps). -/
def dfs (g : Graph) : Nat → List Node → List (Node × List Node) → HashSet Node → Array Node →
    Array Node
  | 0, _, _, _, out => out
  | _ + 1, [], [], _, out => out
  | f + 1, r :: rs, [], seen, out =>
    if seen.contains r then dfs g f rs [] seen out
    else dfs g f rs [(r, g.succ.getD r [])] (seen.insert r) out
  | f + 1, rs, (x, []) :: st, seen, out => dfs g f rs st seen (out.push x)
  | f + 1, rs, (x, y :: ys) :: st, seen, out =>
    if seen.contains y then dfs g f rs ((x, ys) :: st) seen out
    else dfs g f rs ((y, g.succ.getD y []) :: (x, ys) :: st) (seen.insert y) out


/-- `Graph`'s nodes in postorder: outside cycles every node comes after its successors (only
the speed of the labels and hops depends on it). -/
def post (g : Graph) : List Node :=
  let nodes : List Node := g.succ.toList.map (·.1) ++ g.pred.toList.map (·.1)
  let edges := g.succ.fold (fun n _ l => n + l.length) 0
  (dfs g (2 * nodes.length + edges + 1) nodes [] ∅ #[]).toList


/-- Greedy chains over the encoders in creation order: each joins a chain whose last encoder is
one or two edges before it, or starts one (checked afterwards by `chainOk`). -/
def greedy (g : Graph) (encs : List Nat) : Array (List Nat) :=
  let step := fun (st : Array (List Nat) × HashMap Nat Nat) (e : Nat) =>
    let ps := g.pred.getD (.enc e) []
    let cand := (ps ++ ps.flatMap fun z => g.pred.getD z []).findSome? fun z =>
      match z with
      | .enc p => st.2[p]?.map (p, ·)
      | _ => none
    match cand with
    | some (p, c) => (st.1.modify c (e :: ·), (st.2.erase p).insert e c)
    | none => (st.1.push [e], st.2.insert e st.1.size)
  ((encs.foldl step (#[], ∅)).1).map List.reverse


/-- The place of each encoder in the chains. -/
def posOf (cs : Array (List Nat)) : HashMap Nat (Nat × Nat) :=
  table (cs.toList.zipIdx.flatMap fun p => p.1.zipIdx.map fun q => (q.1, (p.2, q.2)))


/-- The pair with the earlier time. -/
def better : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some p, some q => if q.1 < p.1 then some q else some p
  | none, q => q
  | p, none => p


/-- Node `x`'s own host hop: the first time the program saw its encoder's command buffer done. -/
def ownHop (ix : Index) : Node → Option (Nat × Nat)
  | .enc e => match ix.enc[e]? with
    | some i => (minOf (ix.host.getD i.cb [])).map (·, i.cb)
    | none => none
  | _ => none


/-- One update of node `x`'s host hop from its own and its successors'. -/
def hopStep (g : Graph) (ix : Index) (H : HashMap Node (Nat × Nat)) (x : Node) :
    HashMap Node (Nat × Nat) :=
  match (g.succ.getD x []).foldl (fun acc y => better acc H[y]?) (ownHop ix x) with
  | some p => H.insert x p
  | none => H


/-- The later of two times. -/
def later : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | none, b => b
  | a, none => a


def stepOf : Node → Option Nat
  | .step s => some s
  | _ => none


/-- One update of node `x`'s last host step (the latest step with a path to `x`) from its
predecessors'. -/
def lastStep (g : Graph) (L : HashMap Node Nat) (x : Node) : HashMap Node Nat :=
  match (g.pred.getD x []).foldl (fun acc y => later (later acc (stepOf y)) L[y]?) none with
  | some s => L.insert x s
  | none => L


/-- The hub at node `r`: what it reaches and what reaches it. -/
def hubOf (g : Graph) (r : Node) : Option (HashSet Node × HashSet Node) :=
  match reach g.succ g.fuel [r], reach g.pred g.fuel [r] with
  | .ok F, .ok B => some (F, B)
  | _, _ => none


/-- At most this many hubs: encoders spread over the creation order. -/
def maxHubs : Nat := 8


def hubsOf (g : Graph) (encs : List Nat) : List (HashSet Node × HashSet Node) :=
  let k := encs.length / maxHubs + 1
  (encs.zipIdx.filterMap fun p => if p.2 % k == 0 then hubOf g (.enc p.1) else none)


/-- At most this many chains get labels (the longest). -/
def maxChains : Nat := 64


/-- The oracle of graph `g` (`encs`: the encoders in creation order). -/
def oracle (g : Graph) (ix : Index) (encs : List Nat) : Oracle :=
  let cs := (((greedy g encs).qsort (fun a b => b.length < a.length)).toList.take maxChains).filter
    (chainOk g) |>.toArray
  let pos := posOf cs
  let back := post g
  let order := back.reverse
  { chains := cs, pos := pos,
    lab := order.foldl (labStep g pos) (order.foldl (labStep g pos) ∅),
    hop := back.foldl (hopStep g ix) (back.foldl (hopStep g ix) ∅),
    last := order.foldl (lastStep g) (order.foldl (lastStep g) ∅),
    hubs := (hubsOf g encs).toArray }

section Quick
variable (t : Trace) (ix : Index) (O : Oracle)

/-- One operation's use of one buffer, with what the pair check reads. -/
structure Use where
  o : Op
  w : Bool                -- `Obs.w`
  r : Bool                -- `Obs.r`
  fw : Bool               -- an MLX fence kernel on its fence word
  cb : Option CBInfo      -- its command buffer
  ei : Option EncInfo     -- its encoder
  nb : Option Nat         -- the first buffers-scope barrier of its encoder after it
  hh : Option (Nat × Nat) -- `Oracle.hop` of its encoder
  ls : Option Nat         -- `Oracle.last` of its encoder
  hb : List Nat           -- the hubs its encoder reaches
  hf : List Nat           -- the hubs that reach its encoder
  lb : Array Nat          -- its encoder's labels
  cs : List (Nat × Nat)   -- its encoder's indirect command buffer calls (`IcbCall`: lo, hi)


/-- Metal 3 buffers-scope barriers by encoder, textures-scope barriers by encoder, resource
barriers by (encoder, resource). -/
def bufBars : HashMap Nat (List Nat) :=
  group ((t.barriers.filter fun br => !br.m4 && br.buffers).map fun br => (br.enc, br.n))


def texBars : HashMap Nat (List Nat) :=
  group ((t.barriers.filter fun br => !br.m4 && br.textures).map fun br => (br.enc, br.n))


/-- The indirect command buffer calls by encoder. -/
def callsBy : HashMap Nat (List (Nat × Nat)) :=
  group (t.calls.map fun c => (c.enc, (c.lo, c.hi)))


def resBars : HashMap (Nat × Nat) (List Nat) :=
  group ((t.barriers.filter (!·.m4)).flatMap fun br => br.res.map fun u => ((br.enc, u), br.n))


def mkUse (t : Trace) (ix : Index) (O : Oracle) (x : Obs) (bb tb : HashMap Nat (List Nat))
    (cl : HashMap Nat (List (Nat × Nat))) (o : Op) (u : Nat) : Use :=
  let ei := ix.enc[o.enc]?
  let sb := if t.isTex u then tb else bb
  { o := o, w := x.w o u, r := x.r o u, fw := x.fword[o.n]? == some u, cb := ix.cb[o.cb]?, ei := ei,
    nb := minOf ((sb.getD o.enc []).filter (o.n < ·)),
    hh := O.hop[(Node.enc o.enc)]?, ls := O.last[(Node.enc o.enc)]?,
    hb := (List.range O.hubs.size).filter fun i => (O.hubs[i]?.map (·.2.contains (.enc o.enc))).getD false,
    hf := (List.range O.hubs.size).filter fun i => (O.hubs[i]?.map (·.1.contains (.enc o.enc))).getD false,
    lb := O.lab.getD (.enc o.enc) #[], cs := cl.getD o.enc [] }


/-- `IntraOrdered`, from the tables. -/
def intra (rb : HashMap (Nat × Nat) (List Nat)) (a b : Use) (u : Nat) : Bool :=
  match a.ei with
  | some i => !i.compute || (!i.concurrent && !a.cs.any fun (lo, hi) => lo ≤ a.o.n && b.o.n ≤ hi) ||
      a.nb.any (· < b.o.n) ||
      (rb.getD (a.o.enc, u) []).any fun n => decide (a.o.n < n ∧ n < b.o.n)
  | none => true


/-- `Shortcut`, from the tables. -/
def short (a b : Use) (u : Nat) : Bool :=
  !t.untracked u && !a.cb.any (·.mtl4) && !a.ei.any (·.mtl4) &&
    !b.cb.any (·.mtl4) && !b.ei.any (·.mtl4) &&
    (a.o.cb == b.o.cb ||
      match a.cb, b.cb with
      | some ca, some cb => ca.q != 0 && ca.q == cb.q
      | _, _ => false)


/-- `a`'s encoder reaches one whose command buffer the program saw done before `b`'s was
committed. -/
def hop (a b : Use) : Bool :=
  match a.hh, b.cb.bind (·.commit) with
  | some (h, c), some k => c != b.o.cb && decide (h < k)
  | _, _ => false


/-- ... or before a host step that reaches `b`. -/
def hopStep2 (a b : Use) : Bool :=
  match a.hh, b.ls with
  | some (h, c), some s => c != b.o.cb && decide (h < s)
  | _, _ => false


/-- **Cheap sufficient conditions for "ordered"** (`quick_ordered`). -/
def quick (rb : HashMap (Nat × Nat) (List Nat)) (a b : Use) (u : Nat) : Bool :=
  if a.o.enc == b.o.enc then intra rb a b u
  else short t a b u || O.reaches b.lb a.o.enc || a.hb.any (b.hf.contains ·) || hop a b ||
    hopStep2 a b

end Quick

/-- A reported pair: `a`'s and `b`'s positions, the buffer, `verdictFast`'s answer. -/
abbrev Out := Nat × Nat × Nat × Except String Verdict


/-- The enumeration's state: the pairs, how many were found (past `cap` they are counted, not
kept), how many full verdicts were computed (past `budget`: reported undecided). -/
structure St where
  out : List Out
  n : Nat
  spent : Nat
  cache : ReachCache := .empty


/-- What the enumeration needs at every pair. -/
structure Ctx where
  t : Trace
  ix : Index              -- `index t`
  ok : Bool               -- `trust`
  rb : HashMap (Nat × Nat) (List Nat)
  O : Oracle
  gt : Graph
  gf : Graph
  cap : Nat
  budget : Nat


/-- The trusted part may be used: ids distinct (operations: the answers name them by
position), tracked groups strictly ordered. -/
def trust (t : Trace) : Bool := wfB t && trackedOk t (index t) && nodupB (t.ops.map (·.n))


def isOrdered : Except String Verdict → Bool
  | .ok .ordered => true
  | _ => false


def St.add (st : St) (k : Ctx) (o : Out) : St :=
  { st with out := if st.n < k.cap then o :: st.out else st.out, n := st.n + 1 }


/-- What the pair `a`, `b` of buffer `u` reports: a candidate (`a` encoded first) that `quick`
does not settle, with `verdictFast`'s answer unless it is "ordered". Without `trust`, every
candidate is reported undecided. -/
def check (k : Ctx) (a b : Use) (u : Nat) (st : St) : St :=
  if a.o.n < b.o.n && (a.w || b.w) && !(a.r && b.r) && !(a.fw && b.fw) then
    if !k.ok then st.add k (a.o.n, b.o.n, u, .error "trace not well formed")
    else if quick k.t k.O k.rb a b u then st
    else if st.spent < k.budget then
      let (r, cache') := verdictFastCached k.t k.ix k.gt k.gf st.cache a.o b.o u
      let st' := { st with cache := cache' }
      if isOrdered r then { st' with spent := st'.spent + 1 }
      else { st'.add k (a.o.n, b.o.n, u, r) with spent := st'.spent + 1 }
    else st.add k (a.o.n, b.o.n, u, .error "not decided")
  else st


def check2 (k : Ctx) (p q : Use) (u : Nat) (st : St) : St :=
  if p.o.n < q.o.n then check k p q u st else check k q p u st


def emitFor (k : Ctx) (u : Nat) (p : Use) : List Use → St → St
  | [], st => st
  | q :: qs, st => emitFor k u p qs (check2 k p q u st)


def pairsGo (k : Ctx) (u : Nat) : List Use → St → St
  | [], st => st
  | p :: rest, st => pairsGo k u rest (emitFor k u p rest st)


/-- Each operation's uses of the buffers it may access, by buffer (operations of command
buffers never committed left out). -/
def uses (t : Trace) (x : Obs) (O : Oracle) : List (Nat × Use) :=
  let ix := index t
  let bb := bufBars t
  let tb := texBars t
  let cl := callsBy t
  t.ops.flatMap fun o =>
    if (match ix.cb[o.cb]? with | some c => c.commit.isNone | none => false) then []
    else o.bufs.filterMap fun u =>
      if !x.acc o u then none else some (u, mkUse t ix O x bb tb cl o u)


/-- The encoders in creation order. -/
def encOrder (t : Trace) : List Nat :=
  ((t.encs.toArray.qsort fun p q => p.2.n < q.2.n).toList).map (·.1)


/-- The context of trace `t`. -/
def ctx (t : Trace) (mw : Op → Nat → Bool) (cap budget : Nat) : Ctx :=
  let ix := index t
  let gt := graph t mw ix true
  { t := t, ix := ix, ok := trust t, rb := resBars t, O := oracle gt ix (encOrder t), gt := gt,
    gf := graph t mw ix false, cap := cap, budget := budget }


/-- The pairs of context `k`. -/
def pairsWith (k : Ctx) (x : Obs) : St :=
  (group (uses k.t x k.O)).toList.foldl (fun st p => pairsGo k p.1 p.2 st) ⟨[], 0, 0, .empty⟩


/-- **The reported pairs** (`St.n > cap`: some were counted, not kept). -/
def pairs (t : Trace) (mw : Op → Nat → Bool) (x : Obs) (cap budget : Nat) : St :=
  pairsWith (ctx t mw cap budget) x


/-- `host.check_host_races`: a CPU access to the fence word of an MLX fence kernel is the
synchronisation itself, never a host race; any other trap is `HazardRules.hostTier`'s. -/
def hostTierW (t : Trace) (cx : HazardRules.Ctx) (x : Obs) (uid : Nat) (tr : HazardRules.Trap) :
    HazardRules.Tier :=
  if x.fword[tr.op.n]? = some uid then .none else HazardRules.hostTier t cx tr

end AIRLean.HazardPairs
