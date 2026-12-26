import AIRLean.Hazard.CmdOrderExactDefs
import AIRLean.Hazard.HazardRules

namespace AIRLean.HazardPairs
open Std AIRLean.CmdOrder AIRLean.CmdOrder.Exact

/-- Per-binding AIR observations (`mode`: bit 0 accessible, bit 1 may-write, bit 2 read-only;
`fword`: MLX fence kernel fence word). -/
structure Obs where
  mode : HashMap (Nat × Nat) Nat
  fword : HashMap Nat Nat

def Obs.code (x : Obs) (o : Op) (u : Nat) : Nat := x.mode.getD (o.n, u) 3
def Obs.acc (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u != 0
def Obs.w (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u / 2 % 2 == 1
def Obs.r (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u / 4 % 2 == 1

def hop2 (g : Graph) (a b : Nat) : Bool :=
  (g.succ.getD (.enc a) []).contains (.enc b) ||
    (g.succ.getD (.enc a) []).any fun z => (g.succ.getD z []).contains (.enc b)

def chainOk (g : Graph) : List Nat → Bool
  | a :: b :: l => hop2 g a b && chainOk g (b :: l)
  | _ => true

def minOf (l : List Nat) : Option Nat :=
  l.foldl (fun m x => some (match m with | some y => min x y | none => x)) none

structure Oracle where
  chains : Array (List Nat)
  pos : HashMap Nat (Nat × Nat)
  lab : HashMap Node (Array Nat)
  hop : HashMap Node (Nat × Nat)
  last : HashMap Node Nat
  hubs : Array (HashSet Node × HashSet Node)

def Oracle.reaches (O : Oracle) (lb : Array Nat) (e : Nat) : Bool :=
  match O.pos[e]? with | some (c, k) => decide (k < lb.getD c 0) | none => false

def amax (a b : Array Nat) : Array Nat :=
  Array.ofFn (n := max a.size b.size) fun i => max (a.getD i 0) (b.getD i 0)

def bump (a : Array Nat) (c v : Nat) : Array Nat :=
  Array.ofFn (n := max a.size (c + 1)) fun i => if i.val = c then max (a.getD i 0) v else a.getD i 0

def addPred (pos : HashMap Nat (Nat × Nat)) (L : HashMap Node (Array Nat)) (acc : Array Nat)
    (y : Node) : Array Nat :=
  let acc := amax acc (L.getD y #[])
  match y with
  | .enc e => match pos[e]? with | some (c, k) => bump acc c (k + 1) | none => acc
  | _ => acc

def labStep (g : Graph) (pos : HashMap Nat (Nat × Nat)) (L : HashMap Node (Array Nat)) (x : Node) :
    HashMap Node (Array Nat) :=
  L.insert x ((g.pred.getD x []).foldl (addPred pos L) #[])

def dfs (g : Graph) : Nat → List Node → List (Node × List Node) → HashSet Node → Array Node → Array Node
  | 0, _, _, _, out | _ + 1, [], [], _, out => out
  | f + 1, r :: rs, [], seen, out =>
    if seen.contains r then dfs g f rs [] seen out
    else dfs g f rs [(r, g.succ.getD r [])] (seen.insert r) out
  | f + 1, rs, (x, []) :: st, seen, out => dfs g f rs st seen (out.push x)
  | f + 1, rs, (x, y :: ys) :: st, seen, out =>
    if seen.contains y then dfs g f rs ((x, ys) :: st) seen out
    else dfs g f rs ((y, g.succ.getD y []) :: (x, ys) :: st) (seen.insert y) out

def post (g : Graph) : List Node :=
  let nodes : List Node := g.succ.toList.map (·.1) ++ g.pred.toList.map (·.1)
  let edges := g.succ.fold (fun n _ l => n + l.length) 0
  (dfs g (2 * nodes.length + edges + 1) nodes [] ∅ #[]).toList

def greedy (g : Graph) (encs : List Nat) : Array (List Nat) :=
  let step := fun (st : Array (List Nat) × HashMap Nat Nat) (e : Nat) =>
    let ps := g.pred.getD (.enc e) []
    let cand := (ps ++ ps.flatMap fun z => g.pred.getD z []).findSome? fun
      | .enc p => st.2[p]?.map (p, ·)
      | _ => none
    match cand with
    | some (p, c) => (st.1.modify c (e :: ·), (st.2.erase p).insert e c)
    | none => (st.1.push [e], st.2.insert e st.1.size)
  ((encs.foldl step (#[], ∅)).1).map List.reverse

def posOf (cs : Array (List Nat)) : HashMap Nat (Nat × Nat) :=
  table (cs.toList.zipIdx.flatMap fun p => p.1.zipIdx.map fun q => (q.1, (p.2, q.2)))

def optMerge {α : Type} (f : α → α → α) : Option α → Option α → Option α
  | some a, some b => some (f a b)
  | none, b => b
  | a, none => a

def insertOpt {α : Type} (m : HashMap Node α) (x : Node) : Option α → HashMap Node α
  | some v => m.insert x v
  | none => m

def better : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat) :=
  optMerge fun p q => if q.1 < p.1 then q else p

def ownHop (ix : Index) : Node → Option (Nat × Nat)
  | .enc e => (ix.enc[e]?).bind fun i => (minOf (ix.host.getD i.cb [])).map (·, i.cb)
  | _ => none

def hopStep (g : Graph) (ix : Index) (H : HashMap Node (Nat × Nat)) (x : Node) : HashMap Node (Nat × Nat) :=
  insertOpt H x ((g.succ.getD x []).foldl (fun acc y => better acc H[y]?) (ownHop ix x))

def later : Option Nat → Option Nat → Option Nat := optMerge max

def stepOf : Node → Option Nat | .step s => some s | _ => none

def lastStep (g : Graph) (L : HashMap Node Nat) (x : Node) : HashMap Node Nat :=
  insertOpt L x ((g.pred.getD x []).foldl (fun acc y => later (later acc (stepOf y)) L[y]?) none)

def hubOf (g : Graph) (r : Node) : Option (HashSet Node × HashSet Node) :=
  match reach g.succ g.fuel [r], reach g.pred g.fuel [r] with
  | .ok F, .ok B => some (F, B)
  | _, _ => none

def maxHubs : Nat := 8
def maxChains : Nat := 64

def hubsOf (g : Graph) (encs : List Nat) : List (HashSet Node × HashSet Node) :=
  let k := encs.length / maxHubs + 1
  encs.zipIdx.filterMap fun p => if p.2 % k == 0 then hubOf g (.enc p.1) else none

def oracle (g : Graph) (ix : Index) (encs : List Nat) : Oracle :=
  let cs := (((greedy g encs).qsort (fun a b => b.length < a.length)).toList.take maxChains).filter
    (chainOk g) |>.toArray
  let pos := posOf cs
  let back := post g
  let order := back.reverse
  { chains := cs, pos,
    lab := order.foldl (labStep g pos) (order.foldl (labStep g pos) ∅),
    hop := back.foldl (hopStep g ix) (back.foldl (hopStep g ix) ∅),
    last := order.foldl (lastStep g) (order.foldl (lastStep g) ∅),
    hubs := (hubsOf g encs).toArray }

section Quick
variable (t : Trace) (ix : Index) (O : Oracle)

structure Use where
  o : Op
  w : Bool
  r : Bool
  fw : Bool
  cb : Option CBInfo
  ei : Option EncInfo
  nb : Option Nat
  hh : Option (Nat × Nat)
  ls : Option Nat
  hb : List Nat
  hf : List Nat
  lb : Array Nat
  cs : List (Nat × Nat)

def scopeBars (p : Barrier → Bool) : HashMap Nat (List Nat) :=
  group ((t.barriers.filter fun br => !br.m4 && p br).map fun br => (br.enc, br.n))

def bufBars : HashMap Nat (List Nat) := scopeBars t (·.buffers)
def texBars : HashMap Nat (List Nat) := scopeBars t (·.textures)
def callsBy : HashMap Nat (List (Nat × Nat)) := group (t.calls.map fun c => (c.enc, (c.lo, c.hi)))

def resBars : HashMap (Nat × Nat) (List Nat) :=
  group ((t.barriers.filter (!·.m4)).flatMap fun br => br.res.map fun u => ((br.enc, u), br.n))

def mkUse (t : Trace) (ix : Index) (O : Oracle) (x : Obs) (bb tb : HashMap Nat (List Nat))
    (cl : HashMap Nat (List (Nat × Nat))) (o : Op) (u : Nat) : Use :=
  let sb := if t.isTex u then tb else bb
  { o, w := x.w o u, r := x.r o u, fw := x.fword[o.n]? == some u, cb := ix.cb[o.cb]?, ei := ix.enc[o.enc]?,
    nb := minOf ((sb.getD o.enc []).filter (o.n < ·)),
    hh := O.hop[(Node.enc o.enc)]?, ls := O.last[(Node.enc o.enc)]?,
    hb := (List.range O.hubs.size).filter fun i => (O.hubs[i]?.map (·.2.contains (.enc o.enc))).getD false,
    hf := (List.range O.hubs.size).filter fun i => (O.hubs[i]?.map (·.1.contains (.enc o.enc))).getD false,
    lb := O.lab.getD (.enc o.enc) #[], cs := cl.getD o.enc [] }

def intra (rb : HashMap (Nat × Nat) (List Nat)) (a b : Use) (u : Nat) : Bool :=
  match a.ei with
  | some i => !i.compute || (!i.concurrent && !a.cs.any fun (lo, hi) => lo ≤ a.o.n && b.o.n ≤ hi) ||
      a.nb.any (· < b.o.n) || (rb.getD (a.o.enc, u) []).any fun n => decide (a.o.n < n ∧ n < b.o.n)
  | none => true

def short (a b : Use) (u : Nat) : Bool :=
  !t.untracked u && !a.cb.any (·.mtl4) && !a.ei.any (·.mtl4) &&
    !b.cb.any (·.mtl4) && !b.ei.any (·.mtl4) &&
    (a.o.cb == b.o.cb ||
      match a.cb, b.cb with | some ca, some cb => ca.q != 0 && ca.q == cb.q | _, _ => false)

def hopBefore (a b : Use) (target : Option Nat) : Bool :=
  match a.hh, target with
  | some (h, c), some k => c != b.o.cb && decide (h < k)
  | _, _ => false

/-- Cheap sufficient conditions for "ordered" (`quick_ordered`). -/
def quick (rb : HashMap (Nat × Nat) (List Nat)) (a b : Use) (u : Nat) : Bool :=
  if a.o.enc == b.o.enc then intra rb a b u
  else short t a b u || O.reaches b.lb a.o.enc || a.hb.any (b.hf.contains ·) ||
    hopBefore a b (b.cb.bind (·.commit)) || hopBefore a b b.ls

end Quick

abbrev Out := Nat × Nat × Nat × Except String Verdict

structure St where
  out : List Out
  n : Nat
  spent : Nat
  cache : ReachCache := .empty

structure Ctx where
  t : Trace
  ix : Index
  ok : Bool
  rb : HashMap (Nat × Nat) (List Nat)
  O : Oracle
  gt : Graph
  gf : Graph
  cap : Nat
  budget : Nat

def trust (t : Trace) : Bool := wfB t && trackedOk t (index t) && nodupB (t.ops.map (·.n))

def isOrdered : Except String Verdict → Bool | .ok .ordered => true | _ => false

def St.add (st : St) (k : Ctx) (o : Out) : St :=
  { st with out := if st.n < k.cap then o :: st.out else st.out, n := st.n + 1 }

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

def uses (t : Trace) (x : Obs) (O : Oracle) : List (Nat × Use) :=
  let ix := index t; let bb := bufBars t; let tb := texBars t; let cl := callsBy t
  t.ops.flatMap fun o =>
    if (ix.cb[o.cb]?.map (·.commit.isNone)).getD false then []
    else o.bufs.filterMap fun u => if !x.acc o u then none else some (u, mkUse t ix O x bb tb cl o u)

def encOrder (t : Trace) : List Nat :=
  ((t.encs.toArray.qsort fun p q => p.2.n < q.2.n).toList).map (·.1)

def ctx (t : Trace) (mw : Op → Nat → Bool) (cap budget : Nat) : Ctx :=
  let ix := index t; let gt := graph t mw ix true
  { t, ix, ok := trust t, rb := resBars t, O := oracle gt ix (encOrder t), gt,
    gf := graph t mw ix false, cap, budget }

def pairsWith (k : Ctx) (x : Obs) : St :=
  (group (uses k.t x k.O)).toList.foldl (fun st p => pairsGo k p.1 p.2 st) ⟨[], 0, 0, .empty⟩

def pairs (t : Trace) (mw : Op → Nat → Bool) (x : Obs) (cap budget : Nat) : St :=
  pairsWith (ctx t mw cap budget) x

def hostTierW (t : Trace) (cx : HazardRules.Ctx) (x : Obs) (uid : Nat) (tr : HazardRules.Trap) :
    HazardRules.Tier :=
  if x.fword[tr.op.n]? = some uid then .none else HazardRules.hostTier t cx tr

end AIRLean.HazardPairs
