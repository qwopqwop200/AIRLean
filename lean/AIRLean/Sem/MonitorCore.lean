import AIRLean.Sem.Eval
import AIRLean.Sem.Layout
import AIRLean.Sem.MemDefs
import AIRLean.Sem.RulesDefs
import AIRLean.Sem.Float

/-! Taint monitor run alongside the evaluator (`mstep`, `Finding`, `MemShs`, `Races`). -/

namespace AIRLean.Sem.Monitor
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules

/-! ## Findings -/

inductive Basis where
  | access (p : Path) (addr : Sh)
  | div (p : Path) (d : Sh)
  | divOverflow (p : Path) (a d : Sh)
  | unreachable (p : Path)
  | use (p : Path) (s : Sh) (u : Use)
  | unknown

def Basis.Holds : Basis → Prop
  | .access p a => p.high = false ∧ a.isExact = true ∧
      ∀ b, a.bad = some b → b.kind = .gepOob ∧ b.taint = false
  | .div p d => p.high = false ∧ d.isExact = true ∧ d.bad = none
  | .divOverflow p a d => p.high = false ∧ a.bitsExact = true ∧ d.bitsExact = true
  | .unreachable p => p.high = false
  | .use p s _ => p.high = false ∧ ∃ b, s.bad = some b ∧ b.taint = false
  | .unknown => False

structure Finding where
  kind : String
  line : Nat
  tier : Tier
  basis : Basis
  sound : tier = .definite → basis.Holds

def accessTier (p : Path) (a : Sh) : Tier :=
  match a.bad with
  | none => oobTier p a false
  | some b => if b.kind == .gepOob && !b.taint then oobTier p a false else .suspect

theorem accessTier_definite {p : Path} {a : Sh} (h : accessTier p a = .definite) :
    (Basis.access p a).Holds := by
  unfold accessTier at h; split at h
  · obtain ⟨-, h1, h2⟩ := oobTier_definite h; exact ⟨h1, h2, by simp_all⟩
  · split at h
    · obtain ⟨-, h1, h2⟩ := oobTier_definite h; exact ⟨h1, h2, by simp_all⟩
    · cases h

def Finding.access (kind : String) (line : Nat) (p : Path) (a : Sh) : Finding :=
  ⟨kind, line, accessTier p a, .access p a, accessTier_definite⟩

def divTier' (p : Path) (d : Sh) : Tier := if d.bad.isNone then divTier p d else .suspect

theorem divTier'_definite {p : Path} {d : Sh} (h : divTier' p d = .definite) :
    (Basis.div p d).Holds := by
  unfold divTier' at h; split at h
  · next hb => exact ⟨(divTier_definite h).1, (divTier_definite h).2, by simpa using hb⟩
  · cases h

def Finding.div (line : Nat) (p : Path) (d : Sh) : Finding :=
  ⟨"div-by-zero", line, divTier' p d, .div p d, divTier'_definite⟩

def Finding.divOverflow (line : Nat) (p : Path) (a d : Sh) : Finding :=
  ⟨"div-by-zero", line, divOverflowTier p a d, .divOverflow p a d, fun h => divOverflowTier_definite h⟩

def Finding.unreachable (line : Nat) (p : Path) : Finding :=
  ⟨"undef-use", line, unreachableTier p, .unreachable p, fun h => unreachableTier_definite h⟩

def Finding.suspect (kind : String) (line : Nat) : Finding :=
  ⟨kind, line, .suspect, .unknown, fun h => by cases h⟩

def Finding.weaken (f : Finding) : Finding := ⟨f.kind, f.line, .suspect, f.basis, fun h => by cases h⟩

def findingKind : Kind → String
  | .overflow => "int-overflow" | .undef | .gepOob => "undef-use" | .uninit => "uninit-read"
  | .inactive => "inactive-lane-read" | .stale => "oob-tensor" | .race => "race"

def atOrigin : Kind → Bool
  | .overflow | .uninit | .inactive | .stale => true | _ => false

theorem badUse_sound {p : Path} {s : Sh} {u : Use} {t : Tier} (h : badUseTier p s u = some t) :
    t = .definite → (Basis.use p s u).Holds := by
  rintro rfl; obtain ⟨h1, b, hb, ht, -⟩ := badUseTier_definite h; exact ⟨h1, b, hb, ht⟩

def Finding.use? (line : Nat) (p : Path) (s : Sh) (u : Use) : Option Finding :=
  match h : badUseTier p s u, s.bad with
  | some t, some b =>
    some ⟨findingKind b.kind, if atOrigin b.kind && b.line != 0 then b.line else line, t,
      .use p s u, badUse_sound h⟩
  | _, _ => none

@[inline] abbrev pushUse (out : Array Finding) (line : Nat) (pa : Path) (s : Sh) (u : Use) : Array Finding :=
  match Finding.use? line pa s u with | some f => out.push f | none => out

/-! ## Scalar shadows -/

def markNew1 (line : Nat) (x : Sh) (v : Val) : Sh :=
  match x.bad, kindOf v with
  | none, some k => { x with bad := some { kind := k, line, taint := x.lvl != .exact } }
  | _, _ => x

def scalarSh (line : Nat) (args : Array Sh) (res : Val) (approx : Bool) : Sh :=
  let j := args.foldl Sh.join {}
  markNew1 line (if approx then j.approx else j) res

def writeSh (p : Path) (s : Shd) : Shd :=
  match s with
  | .one x => if p.high then .one x.raise else s
  | .many _ => if !p.high && s.clean then .exact else p.write s

/-! ## Program metadata -/

def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
def isSincos (name : String) : Bool := ["air.sincos.", "air.fast_sincos.", "air.precise_sincos."].any (name.startsWith ·)
def isFrexp (name : String) : Bool := name.startsWith "air.frexp" || name.startsWith "___metal_frexp_"

private def texReadPrefixes : List String :=
  ["air.read_texture", "air.sample_texture", "air.gather_texture", "air.is_null_texture",
   "air.fence_texture", "air.atomic_load_explicit_texture",
   "air.read_depth", "air.sample_depth", "air.sample_compare_depth",
   "air.gather_depth", "air.gather_compare_depth", "air.is_null_depth", "air.fence_depth"]

def mayWriteDevice (m : Module) (i : Instr) : Bool :=
  let dev (p : Value) := match m.resolve (Shadow.valTy p) with | .ptr _ as => as == 1 || as == 0 | _ => true
  let hasDevPtr (n : String) := hasSub n ".p1" || hasSub n ".p0"
  match i.op with
  | .store _ p _ | .atomicrmw _ p _ _ | .cmpxchg p .. => dev p
  | .call n _ args _ =>
    if !(n.startsWith "air." || n.startsWith "llvm.") then true
    else ["air.atomic.global", "air.atomic.generic", "air.store.system_coherent.", "air.store.device_coherent."].any (n.startsWith ·) ||
      (["memcpy", "memmove", "memset"].any (hasSub n) && hasDevPtr n) ||
      ((isFrexp n || isSincos n) && (hasDevPtr n || (args[1]?).any dev)) ||
      (hasSub n "simdgroup_matrix" && hasSub n "store" && hasDevPtr n) ||
      (hasSub n "texture" && !(texReadPrefixes.any (n.startsWith ·) || (n.startsWith "air.get_" && (hasSub n "_texture" || hasSub n "_depth"))))
  | _ => false

structure MFn where
  info : FnInfo
  nparams : Nat
  blockOf : Array Nat
  devStores : Array Bool
  rregs : Array (Array Nat)
  rwrites : Array (Array Desc)
  ptrSrc : Std.HashMap Nat (Nat × Nat) := {}
  defPc : Std.HashMap Nat Nat := {}
  deriving Inhabited

def MFn.build (m : Module) (f : Function) : Option MFn := do
  let fi ← FnInfo.build f
  let mut blockOf : Array Nat := #[]
  for h : bi in [0:f.blocks.size] do
    let b := f.blocks[bi]
    let nph := (b.instrs.toList.takeWhile (isPhi ·.op)).length
    let n := b.instrs.size - nph + (if b.instrs.back?.any (isTerm ·.op) then 0 else 1)
    blockOf := blockOf ++ Array.replicate n bi
  let wr := f.blocks.map fun b => b.instrs.any (mayWriteDevice m)
  let mut dev := #[]; let mut rregs := #[]; let mut rwrites := #[]
  for bi in [0:f.blocks.size] do
    let (d, rr, rw) := if (fi.graph[bi]?.getD #[]).size ≥ 2 then
      let inR := (fi.regions[bi]!).1
      ((List.range inR.size).any fun x => inR[x]! && wr[x]!, (fi.regionRegs bi).map (· + 1), fi.regionWrites m f bi)
    else (false, #[], #[])
    dev := dev.push d; rregs := rregs.push rr; rwrites := rwrites.push rw
  let mut ptrSrc := {}; let mut defPc := {}; let mut pc := 0
  for b in f.blocks do
    for i in b.instrs do
      if let (some d, .cast .ptrtoint (.local p _) (.int w)) := (i.res, i.op) then
        if let (some d, some p) := (fi.regs.get? d, fi.regs.get? p) then ptrSrc := ptrSrc.insert (d + 1) (p + 1, w)
      if !isPhi i.op then
        if let some d := i.res.bind fi.regs.get? then defPc := defPc.insert (d + 1) pc
        pc := pc + 1
    if !b.instrs.back?.any (isTerm ·.op) then pc := pc + 1
  return { info := fi, nparams := f.params.length, blockOf, devStores := dev, rregs, rwrites, ptrSrc, defPc }

structure MProg where fns : Array (Option MFn)
def MProg.build (m : Module) : MProg := ⟨(m.functions.filter (!·.isDecl)).toArray.map (MFn.build m)⟩

structure Env (σ : Type) where
  layout : Layout
  alloc? : σ → Nat → Option (Nat × AddrSpace)
  global? : String → Option Val
  approxAt : Nat → Nat → Array Val → Option Bool := fun _ _ _ => none
  extent? : Nat → Option (Nat × Nat) := fun _ => none
  store? : Nat → Option (String × Option Nat) := fun _ => none
  abase? : Nat → Option Nat := fun _ => none
  nonres : Int → Bool := fun _ => false

/-! ## Shadow state -/

structure TSh where
  regs : Array Shd
  stack : List (Array Shd) := []
  path : Path := {}
  mw : UInt8 := 0
  deriving Inhabited

def TSh.start (nregs : Nat) : TSh := { regs := Array.replicate nregs Shd.exact }
def TSh.raiseMw (ts : TSh) (l : UInt8) : TSh := if l > ts.mw then { ts with mw := l } else ts

structure AId where id : Nat deriving BEq
instance : Hashable AId := ⟨fun a => UInt64.ofNat a.id * 0x9E3779B97F4A7C15⟩

structure MemShs where
  m : Std.HashMap AId (MemSh × AddrSpace) := {}
  deriving Inhabited

@[inline] def MemShs.get? (ms : MemShs) (id : Nat) : Option (MemSh × AddrSpace) := ms.m.get? ⟨id⟩
@[inline] def MemShs.insert (ms : MemShs) (id : Nat) (v : MemSh × AddrSpace) : MemShs := ⟨ms.m.insert ⟨id⟩ v⟩
@[inline] def MemShs.modify (ms : MemShs) (id : Nat) (f : MemSh × AddrSpace → MemSh × AddrSpace) : MemShs := ⟨ms.m.modify ⟨id⟩ f⟩
@[inline] def MemShs.fold {δ : Type} (f : δ → Nat → MemSh × AddrSpace → δ) (init : δ) (ms : MemShs) : δ :=
  ms.m.fold (fun acc k v => f acc k.id v) init

def taintWhole (ms : MemShs) (id : Nat) : MemShs × UInt8 :=
  match ms.get? id with
  | some (c, as) => if as == 2 || c.size == 0 then (ms, 0) else (ms.modify id fun (s, as) => (s.taintAll, as), 1)
  | none => (ms, 0)

def taintEverything (ms : MemShs) : MemShs :=
  let ids := ms.fold (fun acc id (_, as) => if as == 2 then acc else acc.push id) #[]
  ids.foldl (fun acc id => acc.modify id fun (s, as) => (s.taintAll, as)) ms

def taintRange (ms : MemShs) (id off n : Nat) : MemShs :=
  match ms.get? id with
  | some (_, as) => if as == 2 then ms else ms.modify id fun (s, as) => (s.taint off n, as)
  | none => ms

private def isUndefOrPoison : Val → Bool | .undef _ | .poison _ => true | _ => false

def constSh : Val → Shd
  | .undef _ | .poison _ => .one { bad := some { kind := .undef, line := 0 } }
  | .vec es =>
    if es.size > 0 && es.all isUndefOrPoison then .one { bad := some { kind := .undef, line := 0 } }
    else if es.any isUndefOrPoison then .many (es.attach.map fun ⟨e, _⟩ => constSh e) else .exact
  | .agg es => if es.attach.any (fun ⟨e, _⟩ => !(constSh e).isExact || (constSh e).summary.bad.isSome)
      then .many (es.attach.map fun ⟨e, _⟩ => constSh e) else .exact
  | _ => .exact

@[inline] def shOf (regs : Array Shd) : Opnd → Shd
  | .reg i => regs.getD i .exact | .const v => constSh v

def isScalarVal : Val → Bool | .vec _ | .agg _ => false | _ => true

def resSh (line : Nat) (args : Array Shd) (res : Val) (approx : Bool) : Shd :=
  if !approx && args.all (fun | .one x => x.isExact && x.bad.isNone | _ => false) &&
      (match res with | .vec _ | .agg _ | .poison _ | .undef _ => false | _ => true) then .exact
  else if isScalarVal res && args.all (fun | .one _ => true | _ => false) then
    .one (scalarSh line (args.map fun | .one x => x | _ => {}) res approx)
  else opSh line args res approx

def ptrOf? : Val → Option Ptr | .ptr _ p => some p | _ => none

def lvlSh : Lvl → Shd | .exact => .exact | l => .one { lvl := l }

/-! ## Memory shadows of loads and stores -/

inductive LTree where
  | leaf (off size : Nat) (int : Bool)
  | node (xs : Array LTree)
  | run (off n stride size : Nat) (int : Bool)
  deriving Inhabited

def LTree.elems : LTree → Array LTree
  | .leaf .. => #[] | .node xs => xs
  | .run o n st sz int => Array.ofFn (n := n) fun i => .leaf (o + i.val * st) sz int

def LTree.shift (d : Nat) : LTree → LTree
  | .leaf o n int => .leaf (o + d) n int
  | .node xs => .node (xs.attach.map fun ⟨x, _⟩ => LTree.shift d x)
  | .run o n st sz int => .run (o + d) n st sz int

def LTree.span : LTree → Option (Nat × Nat)
  | .leaf o n _ => some (o, o + n)
  | .run o n st sz _ => if st == sz then some (o, o + n * sz) else none
  | .node xs =>
    if h : 0 < xs.size then
      xs.attach.foldl (fun acc ⟨x, _⟩ => match acc, x.span with
        | some (lo, hi), some (lo', hi') => if hi == lo' then some (lo, hi') else none
        | _, _ => none) (xs[0].span.map fun (lo, _) => (lo, lo))
    else none

def LTree.rep (x : LTree) (n s o : Nat) : LTree :=
  match x with
  | .leaf 0 sz int => if n > 0 then .run o n s sz int else .node #[]
  | _ => .node (Array.ofFn (n := n) fun i => x.shift (o + i.val * s))

def ltree (L : Layout) : Nat → Ty → Nat → Option LTree
  | 0, _, _ => none
  | f + 1, t, o => match L.resolve t with
    | .int w => some (.leaf o ((w + 7) / 8) true)
    | .float k => some (.leaf o (k.bits / 8) false)
    | .ptr .. => some (.leaf o 8 false)
    | t@(.vec n e) => match L.resolve e with
      | .int 1 => some (.leaf o ((n + 7) / 8) true)
      | _ => do return (← ltree L f e 0).rep n (← (L.stride t).toOption) o
    | t@(.arr n e) => do return (← ltree L f e 0).rep n (← (L.stride t).toOption) o
    | .struct fs packed => do
      let offs ← (L.fieldOffsets fs packed).toOption
      return .node (← (fs.zip offs).mapM fun (ft, fo) => ltree L f ft (o + fo)).toArray
    | _ => none

def leafFast (ms : MemSh) (off n : Nat) : Option Shd :=
  if n == 0 then none else
  let acc := ms.scan off (off + n) 0xFF00
  let any := acc.toUInt8; let all := (acc >>> 8).toUInt8
  if any &&& fBad == 0 && any &&& fStale != 0 then none else
  let lvl := (if any &&& fGen != 0 then Lvl.gen else .exact).join (if any &&& fApx != 0 then .apx else .exact)
  if any &&& fBad == 0 then if all &&& fInit != 0 then some (lvlSh lvl) else none
  else if all &&& fBad != 0 then
    match ms.bads.get? off with
    | some x => some (.one { lvl, bad := some (if x.part.isNone then x else { x with part := none }) })
    | none => none
  else none

def runLoad (ms : MemSh) (base o n st sz : Nat) (slow : Nat → Shd) (i : Nat) (prev : Shd) (out : Array Shd) : Array Shd :=
  if i < n then
    let off := o + i * st
    let x := match leafFast ms (base + off) sz with
      | some x => match x, prev with
        | .one a, .one b => if a.bad.isSome && a == b then prev else x
        | _, _ => x
      | none => slow off
    runLoad ms base o n st sz slow (i + 1) x (out.push x)
  else out
termination_by n - i

def loadSh (ms : MemSh) (id base line : Nat) : LTree → Shd
  | .leaf o n int => leaf o n int
  | t@(.node xs) =>
    let body := .many (xs.attach.map fun ⟨x, _⟩ => match x with | .leaf o n int => elemAt o n int | _ => loadSh ms id base line x)
    match t.span with
    | some (lo, hi) => if lo < hi && ms.exactIn (base + lo) (hi - lo) then .exact else body
    | none => body
  | t@(.run o n st sz int) =>
    let body := .many (runLoad ms base o n st sz (leaf · sz int) 0 .exact (Array.mkEmpty n))
    match t.span with
    | some (lo, hi) => if lo < hi && ms.exactIn (base + lo) (hi - lo) then .exact else body
    | none => body
where
  leaf (o n : Nat) (int : Bool) : Shd :=
    let s := ms.load (base + o) n line int
    .one (if ms.anyIn (base + o) n fBad then s else { s with bad := s.bad.map fun b => { b with loc := some (id, base + o, n) } })
  elemAt (o n : Nat) (int : Bool) : Shd := (leafFast ms (base + o) n).getD (leaf o n int)

def leafShs (s : Shd) : LTree → Array (Sh × Nat × Nat)
  | .leaf o n _ => #[(s.summary, o, n)]
  | .node xs =>
    let rec go (i : Nat) (acc : Array (Sh × Nat × Nat)) : List LTree → Array (Sh × Nat × Nat)
      | [] => acc | x :: rest => go (i + 1) (acc ++ leafShs (s.get i) x) rest
    go 0 #[] xs.toList
  | .run o count stride n _ => (Array.range count).map fun i => ((s.get i).summary, o + i * stride, n)

def reportable (ext : Option (Nat × Nat)) (sp : AddrSpace) (base : Int) (n : Nat) (s : Shd) (lt : LTree) :
    Option (Sh × Bool) := Id.run do
  let parts := match s with | .one x => #[(x, 0, n)] | .many _ => leafShs s lt
  let mut unknown : Option Sh := none
  for (x, o, k) in parts do
    let some b := x.bad | continue
    if b.kind != .stale then return some (x, false)
    match if sp == 1 then ext else none with
    | none => if unknown.isNone then unknown := some x
    | some (lo, hi) => if !(base + o ≥ hi || base + o + k ≤ lo) then return some (x, false)
  return unknown.map (·, true)

def storeLeaf (ms : MemSh) (off n : Nat) (s : Sh) : MemSh :=
  match s.bad with
  | some b => match b.kind, b.part with
    | .uninit, some (u, t) =>
      if n ≤ 8 then
        (List.range n).foldl (fun m i =>
          let mask : UInt64 := (0xFF : UInt64) <<< (8 * i).toUInt64
          if u &&& mask != 0 then m.store (off + i) 1 { lvl := s.lvl, bad := some { b with part := none } }
          else m.store (off + i) 1 { lvl := if t &&& mask != 0 || b.taint then s.lvl else .exact, bad := none }) ms
      else ms.store off n s
    | _, _ => ms.store off n s
  | none => ms.store off n s

def storeLeafRuns (base : Nat) (ms : MemSh) (xs : Array LTree) (ys : Array Shd) : MemSh :=
  let (ms, run) := (xs.zip ys).foldl (init := (ms, (none : Option (Nat × Nat × Sh))))
    fun (ms, run) (x, y) => match x with
      | .leaf o n _ =>
        let sh := y.summary
        match run with
        | some (a, k, r) =>
          if r == sh && r.bad.all (·.part.isNone) then (ms, some (a, k + n, r))
          else (storeLeaf ms (base + a) k r, some (o, n, sh))
        | none => (ms, some (o, n, sh))
      | _ => (ms, run)
  match run with | some (a, k, r) => storeLeaf ms (base + a) k r | none => ms

def storeSh (s : Shd) (base : Nat) (ms : MemSh) : LTree → MemSh
  | .leaf o n _ => storeLeaf ms (base + o) n s.summary
  | t@(.run ..) =>
    let xs := t.elems
    let fallback := fun () => xs.zipIdx.foldl (fun m (x, i) => match x with
      | .leaf o' n' _ => storeLeaf m (base + o') n' (s.get i).summary | _ => m) ms
    match s, t.span with
    | .one x, some (lo, hi) => if x.bad.all (·.part.isNone) then storeLeaf ms (base + lo) (hi - lo) x else fallback ()
    | .many ys, some _ => if ys.size == xs.size && xs.all (· matches .leaf ..) then storeLeafRuns base ms xs ys else fallback ()
    | _, _ => fallback ()
  | t@(.node xs) =>
    let fallback := fun () => xs.attach.zipIdx.foldl (fun m (⟨x, _⟩, i) => storeSh (s.get i) base m x) ms
    match s, t.span with
    | .one x, some (lo, hi) => if x.bad.all (·.part.isNone) then storeLeaf ms (base + lo) (hi - lo) x else fallback ()
    | .many ys, some _ => if ys.size == xs.size && xs.all (· matches .leaf ..) then storeLeafRuns base ms xs ys else fallback ()
    | _, _ => fallback ()

/-! ## One monitored step -/

section
variable {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog) (mp : MProg)

def opndRoots (mf : MFn) : Opnd → Option (Array Root)
  | .reg r => if r = 0 then none else if r - 1 < mf.nparams then some #[.param (r - 1)] else (mf.info.roots[r - 1]?).getD none
  | .const _ => none

def taintRoots (regs : Array Val) (sh : Array Shd) (ms : MemShs) : Option (Array Root) → MemShs × UInt8
  | none => (taintEverything ms, 2)
  | some rs => Id.run do
    let mut ms := ms; let mut l : UInt8 := 0
    for r in rs do
      let (v, s) := match r with
        | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
        | .global g => ((env.global? g).getD unset, .exact)
      match ptrOf? v with
      | some q =>
        if s.isExact then let (ms', l') := taintWhole ms q.alloc; ms := ms'; l := max l l'
        else return (taintEverything ms, 2)
      | none => return (taintEverything ms, 2)
    return (ms, l)

def descExact (mf : MFn) (regs : Array Val) (sh : Array Shd)
    (scratch : Array Nat → Option (Array Val)) (d : Desc) : Option (Ptr × Nat) :=
  let clean (r : Nat) : Bool := (sh.getD (r + 1) .exact).clean
  match d.exactOK, d.bytes, d.ptr with
  | true, some n, some v =>
    let vs : Option (Val × Bool) := match v with
      | .local nm _ => (mf.info.regs.get? nm).bind fun r =>
        if d.chain.isEmpty then some (regs.getD (r + 1) unset, clean r)
        else (scratch d.chain).map fun rs => (rs.getD (r + 1) unset, d.leaves.all clean)
      | .global g _ => (env.global? g).map (·, true)
      | _ => none
    match vs with | some (pv, true) => (ptrOf? pv).map (·, n) | _ => none
  | _, _, _ => none

def taintDescs (mf : MFn) (regs : Array Val) (sh : Array Shd) (ms : MemShs) (ds : Array Desc)
    (scratch : Array Nat → Option (Array Val)) : MemShs × UInt8 := Id.run do
  let mut ms := ms; let mut l : UInt8 := 0
  for d in ds do
    match descExact env mf regs sh scratch d with
    | some (q, n) =>
      if q.alloc == 0 then let (ms', l') := taintRoots env regs sh ms d.roots; ms := ms'; l := max l l'
      else if 0 ≤ q.off then ms := taintRange ms q.alloc q.off.toNat n
      else if 0 < q.off + n then ms := taintRange ms q.alloc 0 (q.off + n).toNat
    | none =>
      match d.ptr with
      | none => return (taintEverything ms, 2)
      | some _ => let (ms', l') := taintRoots env regs sh ms d.roots; ms := ms'; l := max l l'
  return (ms, l)

def simdMatrix : String := "air.simdgroup_matrix_8x8_"

def matrixSh (line : Nat) (name : String) (s : Shd) (res : Val) : Shd :=
  if hasSub name "_init_filled" then
    match res with
    | .vec es => if s.clean then .exact else .many (Array.replicate es.size (.one s.summary))
    | _ => s
  else if hasSub name "_init_diag" then .one s.summary
  else resSh line #[s] res true

def copyBytes (src : MemSh) (o1 : Nat) (dst : MemSh) (o2 n : Nat) : MemSh := Id.run do
  let mut bads := dst.bads; let mut d := { dst with bads := {} }
  for i in [0:n] do
    let (a, b) := (o1 + i, o2 + i); let x := src.byte a
    bads := match src.bads.get? a with
      | some y => if x &&& fBad != 0 then bads.insert b y else bads.erase b | none => bads.erase b
    d := d.setRange b (b + 1) 0 x
  return { d with bads }

def frexpStoreBytes : Val → Nat | .vec es => es.size * 4 | _ => 4

def sincosStoreBytes : Val → Nat
  | .flt k _ => k.bits / 8
  | .vec es => match (es[0]? : Option Val) with | some (.flt k _) => es.size * (k.bits / 8) | _ => es.size * 4
  | _ => 4

def frexpNonNormal : Val → Bool
  | .flt k b => Float.isInf k b || Float.isNaN k b || Float.isSub k b
  | .vec es => es.any fun | .flt k b => Float.isInf k b || Float.isNaN k b || Float.isSub k b | _ => true
  | _ => true

def callWrites (mf : MFn) (regs : Array Val) (sh : Array Shd) (pa : Path) (name : String)
    (args : Array Opnd) (ms : MemShs) : MemShs × UInt8 :=
  let arg (i : Nat) : Opnd := args.getD i (.const unset)
  let sa (i : Nat) : Sh := (shOf sh (arg i)).summary
  let exact (i : Nat) : Bool := (sa i).isExact && (sa i).bad.isNone
  let len (i : Nat) : Option Nat := match fetch regs (arg i) with | .int _ v => some v.toNat | _ => none
  let cell (i : Nat) : Option (Ptr × MemSh × AddrSpace) := do
    let q ← ptrOf? (fetch regs (arg i)); let (c, sp) ← ms.get? q.alloc
    if q.off < 0 then none else some (q, c, sp)
  let write (d : Nat) (exactOps : Bool) (n : Nat) (f : Ptr → MemSh → MemSh) : MemShs × UInt8 :=
    if !(exact d && exactOps) then taintRoots env regs sh ms (opndRoots mf (arg d))
    else match cell d with
      | some (q, _, _) => (ms.modify q.alloc fun (c, sp) =>
          let c := f q c; (if pa.high then c.taint q.off.toNat n else c, sp), 0)
      | none => (taintEverything ms, 2)
  let storeWrite (d : Nat) (exactOps : Bool) (n : Nat) (s : Sh) : MemShs × UInt8 :=
    write d exactOps n fun q c => c.store q.off.toNat n s
  if name.startsWith "llvm.memset" then
    match len 2 with
    | some n => let v := sa 1; storeWrite 0 (exact 2) n (if v.bad.isSome then { lvl := .both } else v)
    | none => (taintEverything ms, 2)
  else if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" then
    match len 2, cell 1 with
    | some n, some (q1, src, _) => write 0 (exact 1 && exact 2) n fun q c => copyBytes src q1.off.toNat c q.off.toNat n
    | _, _ => (taintEverything ms, 2)
  else if name.startsWith simdMatrix && hasSub name "_store" then taintRoots env regs sh ms (opndRoots mf (arg 1))
  else if isFrexp name then
    let v0 := fetch regs (arg 0)
    storeWrite 1 true (frexpStoreBytes v0) (if frexpNonNormal v0 then (sa 0).approx else sa 0)
  else if isSincos name then storeWrite 1 true (sincosStoreBytes (fetch regs (arg 0))) (sa 0).approx
  else (ms, 0)

def inside (m : σ) (q : Ptr) : Option Bool :=
  if q.alloc = 0 then
    if (2 ^ 32 : Int) ≤ q.off ∧ q.off < 2 ^ 48 then (if env.nonres q.off then some true else none) else some false
  else (env.alloc? m q.alloc).map fun (size, _) => decide (0 ≤ q.off ∧ q.off ≤ size)

private def isZeroF : Val → Bool | .flt k b => Float.isZero k b | _ => false

def isFma (name : String) : Bool :=
  match name.splitOn "." with
  | _ :: b :: _ => ["fma", "fmuladd", "fast_fma", "precise_fma"].contains b | _ => false

def fmaSh (sa sb sc : Shd) (a b : Val) : Shd :=
  match a, b with
  | .vec xs, .vec ys => .many ((xs.zip ys).zipIdx.map fun ((x, y), i) =>
      .one ((mulSh (sa.get i).summary (sb.get i).summary (isZeroF x) (isZeroF y)).join (sc.get i).summary))
  | _, _ => match sa, sb, sc with
    | .one x, .one y, .one z => .one ((mulSh x y (isZeroF a) (isZeroF b)).join z)
    | _, _, _ => .one ((mulSh (sa.get 0).summary (sb.get 0).summary (isZeroF a) (isZeroF b)).join (sc.get 0).summary)

def moveSh (pa : Path) (regs : Array Shd) : List (Nat × Opnd) → Array Shd
  | [] => regs
  | [(d, s)] => regs.setIfInBounds d (writeSh pa (shOf regs s))
  | [(d, s), (d', s')] =>
    let v := writeSh pa (shOf regs s); let v' := writeSh pa (shOf regs s')
    (regs.setIfInBounds d v).setIfInBounds d' v'
  | moves => (moves.map fun (d, s) => (d, writeSh pa (shOf regs s))).foldl (fun r (d, s) => r.setIfInBounds d s) regs

def takenEdge (es : List Edge) (pc : Nat) : Option Edge := es.find? (·.pc == pc)

def addrUse (write : Bool) (line : Nat) (pa : Path) (a : Sh) (out : Array Finding) : Array Finding × Bool :=
  match a.bad with
  | some b =>
    if b.kind == Kind.gepOob then (out.push (Finding.suspect (if write then "oob-write" else "oob-read") line), true)
    else (pushUse out line pa a .address, true)
  | none => (out, !a.isExact)

def addrTaint (mf : MFn) (regs : Array Val) (sh : Array Shd) (pa : Path) (ptr : Opnd) (a : Sh)
    (ms : MemShs) : MemShs × UInt8 :=
  let gepOk := match a.bad with | some b => b.kind == Kind.gepOob && !b.taint | none => false
  if pa.high || (a.isExact && a.bad.isNone) || (gepOk && a.isExact) then (ms, 0)
  else taintRoots env regs sh ms (opndRoots mf ptr)

def faultFinding (pa : Path) (sh : Array Shd) (op : POp) (f : Fault) (line : Nat) : Array Finding :=
  let use (o : Opnd) (u : Use) : Array Finding :=
    match Finding.use? line pa (shOf sh o).summary u with | some x => #[x] | none => #[Finding.suspect "undef-use" line]
  match op, f with
  | .load _ a _, .poisonUse _ | .store _ _ a _, .poisonUse _ => use a .address
  | .load _ a _, .oob .. | .load _ a _, .nullDeref _ | .load _ a _, .dead .. => access "oob-read" a
  | .store _ _ a _, .oob .. | .store _ _ a _, .nullDeref _ | .store _ _ a _, .dead ..
  | .store _ _ a _, .constWrite .. => access "oob-write" a
  | .ibin _ _ _ _ b, .poisonUse _ => use b .divisor
  | .ibin _ _ _ _ b, .divByZero =>
    let d := (shOf sh b).summary
    if d.bad.isSome then use b .divisor else #[Finding.div line pa d]
  | .ibin _ _ _ a b, .divOverflow => #[Finding.divOverflow line pa (shOf sh a).summary (shOf sh b).summary]
  | .condbr c .., .poisonUse _ | .switch c .., .poisonUse _ => use c (.branch true)
  | .fault _, .unreachable => #[Finding.unreachable line pa]
  | .ext name _ args, .nullDeref false =>
    if name == "airlean.function_table_entry_not_set" then #[Finding.access "oob-read" line pa {}]
    else if name == "airlean.indirect_call" then access "oob-read" (args.getD 0 (.const unset))
    else #[Finding.suspect "fault" line]
  | .ext _ _ _, .poisonUse "overlapping llvm.memcpy" | _, .unsupported _ | _, .budget => #[]
  | _, _ => #[Finding.suspect "fault" line]
where
  access (kind : String) (a : Opnd) : Array Finding :=
    let s := (shOf sh a).summary
    let pre := match s.bad with | some b => if b.kind == Kind.gepOob then #[] else pushUse #[] line pa s .address | none => #[]
    pre.push (Finding.access kind line pa s)

def addrExact (m : σ) (p q : Ptr) (eq : Bool) : Bool :=
  let (p, q) := if p.alloc > q.alloc then (q, p) else (p, q)
  if q.alloc < firstId || p.alloc == q.alloc then true else
  if eq && q.alloc ≥ Eval.unlinkedFnAlloc && p.alloc == 0 && p.off == 0 then true else
  match env.alloc? m q.alloc, env.store? q.alloc with
  | some (bsize, bsp), some (bkind, bstore) =>
    if p.alloc < firstId then
      p.off < 2 ^ 32 && ["buffer", "bytes", "global"].contains bkind && (bsp == 1 || bsp == 2) &&
        0 ≤ q.off && q.off ≤ bsize
    else eq && match env.alloc? m p.alloc, env.store? p.alloc with
      | some (asize, _), some (_, some astore) =>
        bstore.any (· != astore) && 0 ≤ p.off && p.off < asize && 0 ≤ q.off && q.off < bsize
      | _, _ => false
  | _, _ => false

@[inline] def lvlCode : Lvl → UInt8 | .exact => 0 | .apx => 1 | .gen => 2 | .both => 3
@[inline] def codeLvl (c : UInt8) : Lvl := if c == 0 then .exact else if c == 1 then .apx else if c == 2 then .gen else .both

@[inline] def opndCode (regs : Array Shd) : Opnd → UInt8
  | .reg i => match regs[i]? with
    | some (.one s) => if s.bad.isNone then lvlCode s.lvl else 4 | some (.many _) => 4 | none => 0
  | .const v => match v with
    | .undef _ | .poison _ => 4
    | .vec _ | .agg _ => match constSh v with
      | .one s => if s.bad.isNone then lvlCode s.lvl else 4 | .many _ => 4
    | _ => 0

@[inline] def notPtr (mf : MFn) : Opnd → Bool
  | .reg r => mf.ptrSrc.isEmpty || !mf.ptrSrc.contains r | .const _ => true

def fastLvl (mf : MFn) (regs : Array Val) (ts : TSh) (op : POp) : UInt8 :=
  if ts.path.high then 4 else
  let sh := ts.regs
  match op with
  | .ibin bop _ _ a b => match bop with
    | .and | .sub => if notPtr mf a && notPtr mf b then opndCode sh a ||| opndCode sh b else 4
    | _ => opndCode sh a ||| opndCode sh b
  | .fbin _ _ _ a b | .fcmp _ _ _ a b => opndCode sh a ||| opndCode sh b
  | .icmp _ _ a b =>
    let int (x : Opnd) := notPtr mf x && match fetch regs x with | .ptr .. | .vec _ => false | _ => true
    if int a && int b then opndCode sh a ||| opndCode sh b else 4
  | .fneg _ _ a => opndCode sh a
  | .cast op _ _ _ a _ => match op with | .ptrtoint => 4 | _ => opndCode sh a
  | .gep _ _ base idx _ => idx.foldl (fun c x => c ||| opndCode sh x) (opndCode sh base)
  | .select c _ _ _ => opndCode sh c
  | _ => 4

structure MRes (σ : Type) where
  o : Out σ Unit
  ts : TSh
  ms : MemShs
  out : Array Finding

private def gepMoved (idx : Array Opnd) (q q0 : Ptr) : Bool :=
  q.off != q0.off || idx.any (fun | .reg _ => true | _ => false)

private def gepInboundsSh (m : σ) (line : Nat) (paHigh : Bool) (inb : Bool) (idx : Array Opnd)
    (res baseVal : Val) (s : Shd) : Shd :=
  match res, baseVal with
  | .ptr _ q, .ptr _ q0 =>
    if inb && gepMoved idx q q0 && s.summary.bad.isNone then
      match inside env m q with
      | some true => s
      | some false => .one { lvl := s.summary.lvl, bad := some { kind := .gepOob, line, taint := !s.isExact || paHigh } }
      | none => s.raise
    else s
  | _, _ => s

def mfast (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding) (ins : PI) (l : Lvl) : MRes σ :=
  let approx := (env.approxAt t.fn t.pc t.regs).getD (ins.note &&& noteApprox != 0)
  let o := step ops p (fun _ _ _ _ => ()) t m ()
  match o with
  | .stop (.fault f fl) .. => ⟨o, ts, ms, out ++ faultFinding ts.path ts.regs ins.op f fl⟩
  | .stop .. => ⟨o, ts, ms, out⟩
  | .next t' m' _ =>
    let regs := t'.regs; let res := regs.getD ins.dst unset
    let sh := ts.regs; let ts := { ts with regs := #[] }
    let s0 := lvlSh (if approx then l.join .apx else l)
    let sm := if fresh res then markNew ins.line s0 res else s0
    let s : Shd := match ins.op with
      | .fbin .fmul .. => s0
      | .ibin .. | .fbin .. | .fcmp .. | .icmp .. | .fneg .. | .cast .. => sm
      | .gep _ fl base idx _ => gepInboundsSh env m' ins.line false (ins.hasInbounds fl) idx res (fetch regs base) sm
      | .select c a b _ => match fetch regs c, shOf sh (match fetch regs c with | .int _ x => if x != 0 then a else b | _ => a) with
        | .int _ _, .one x => .one (x.join { lvl := l })
        | _, _ => selectSh (shOf sh c) (shOf sh a) (shOf sh b) (fetch regs c)
      | _ => resSh ins.line #[] res approx
    ⟨o, { ts with regs := sh.setIfInBounds ins.dst (writeSh ts.path s) }, ms, out⟩
where
  fresh : Val → Bool
    | .poison _ | .undef _ => true | .vec es | .agg es => es.any isUndefOrPoison | _ => false

structure Pre where
  t : Thread
  ms : MemShs
  pc : Nat
  depth : Nat
  dst : Nat
  cs : Sh
  pa' : Path
  approx : Bool
  enter : Bool
  mw : UInt8

def scratchRegs (mf : MFn) (t : Thread) (m : σ) (chain : Array Nat) : Option (Array Val) := Id.run do
  let mut u := t
  for r in chain do
    let some pc := mf.defPc.get? (r + 1) | return none
    match step ops p (fun _ _ _ _ => ()) { u with pc } m () with
    | .next u' .. =>
      let ins := (p.fns.getD u.fn default).code.getD pc default
      if let .gep _ fl base idx _ := ins.op then
        if ins.hasInbounds fl then
          if let (.ptr _ q, .ptr _ q0) := (u'.regs.getD ins.dst unset, fetch u.regs base) then
            if gepMoved idx q q0 && inside env m q != some true then return none
      u := u'
    | .stop .. => return none
  return some u.regs

@[noinline] def mpre (mf : MFn) (t : Thread) (m : σ) (ins : PI) (ts : TSh) (ms : MemShs) : Pre :=
  let approx := (env.approxAt t.fn t.pc t.regs).getD (ins.note &&& noteApprox != 0)
  match match ins.op with | .condbr c .. | .switch c .. => some c | _ => none with
  | some c =>
    let bb := mf.blockOf.getD t.pc 0
    let cs := (shOf ts.regs c).summary
    let (pa', enter) := ts.path.branch mf.info t.depth bb cs
    let (ms, mw) := if enter then taintDescs env mf t.regs ts.regs ms (mf.rwrites.getD bb #[]) (scratchRegs env ops p mf t m) else (ms, 0)
    { t, ms, pc := t.pc, depth := t.depth, dst := t.dst, cs, pa', approx, enter, mw }
  | none => { t, ms, pc := t.pc, depth := t.depth, dst := t.dst, cs := {}, pa' := ts.path, approx, enter := false, mw := 0 }

@[inline] def mslow (ctl : Bool) (mf : MFn) (t : Thread) (m : σ) (ts : TSh) (ms : MemShs)
    (out : Array Finding) (ins : PI) : MRes σ :=
  let ⟨t, ms, pc, depth, dst, cs, pa', approx0, enter, mw⟩ := match ctl with
    | true => mpre env ops p mf t m ins ts ms
    | false => ({ t, ms, pc := 0, depth := 0, dst := 0, cs := {}, pa' := ts.path, approx := false, enter := false, mw := 0 } : Pre)
  let ts := ts.raiseMw mw
  let o := step ops p (fun _ _ _ _ => ()) t m ()
  let regs := match o with | .next t' .. | .stop _ t' .. => t'.regs
  let pa := ts.path; let sh := ts.regs; let line := ins.line
  let setD (ts : TSh) (s : Shd) : TSh := { ts with regs := ts.regs.setIfInBounds ins.dst (writeSh ts.path s) }
  let res (t' : Thread) : Val := t'.regs.getD ins.dst unset
  let jump (t' : Thread) (e? : Option Edge) (ts : TSh) : TSh :=
    let (regs, path) := (ts.regs, ts.path); let ts := { ts with regs := #[] }
    let regs := match e? with | some e => moveSh path regs e.moves | none => regs
    { ts with regs, path := path.arrive depth (mf.blockOf.getD t'.pc 0) }
  let branch (t' : Thread) (es : List Edge) : MRes σ :=
    let bb := mf.blockOf.getD pc 0
    let out := if cs.bad.isSome then pushUse out line pa cs (.branch (mf.devStores.getD bb true)) else out
    let regs := ts.regs; let ts := { ts with regs := #[] }
    let regs := if enter then (mf.rregs.getD bb #[]).foldl (fun r x => r.modify x Shd.raise) regs else regs
    ⟨o, jump t' (takenEdge es t'.pc) { ts with regs, path := pa' }, ms, out⟩
  match o with
  | .stop (.fault f fl) _ _ _ =>
    let (ms, mw) := match ins.op with | .store _ _ a _ => addrTaint env mf regs sh pa a (shOf sh a).summary ms | _ => (ms, 0)
    ⟨o, ts.raiseMw mw, ms, out ++ faultFinding pa sh ins.op f fl⟩
  | .stop _ _ _ _ => ⟨o, ts, ms, out⟩
  | .next t' m' _ =>
    let approx := if ctl then approx0 else (env.approxAt t'.fn (t'.pc - 1) t'.regs).getD (ins.note &&& noteApprox != 0)
    let pushCallFrame (callArgs : Array Opnd) (taint : Bool) (pa' : Path) (ms : MemShs) (mw : UInt8) : MRes σ :=
      let callee := p.fns.getD t'.fn default
      let regs := (List.range callArgs.size).foldl (fun r i =>
        let s := shOf sh callArgs[i]!
        r.setIfInBounds (i + 1) (if taint then s.raise else s)) (Array.replicate callee.nregs Shd.exact)
      ⟨o, ({ ts with regs, stack := sh :: ts.stack, path := pa' }).raiseMw mw, ms, out⟩
    match ins.op with
    | .ibin op _ _ a b =>
      let sb := (shOf sh b).summary
      if isDiv op && sb.bad.isSome then ⟨o, setD ts (.one { lvl := .both }), ms, pushUse out line pa sb .divisor⟩ else
      let s := resSh line #[shOf sh a, shOf sh b] (res t') approx
      let src : Opnd → Option Nat | .reg r => (mf.ptrSrc.get? r).map (·.1) | .const _ => none
      let ptrAt (r : Nat) : Option Ptr := ptrOf? (fetch regs (.reg r))
      let s := if s.summary.bad.isSome || !isScalarVal (res t') then s else
        match op, src a, src b, b with
        | .and, some pa, _, .const (.int _ y) => match ptrAt pa with
          | some q => if y < 16 && q.alloc ≥ firstId && (env.store? q.alloc).any (·.1 == "buffer") &&
              (env.abase? q.alloc).any (· % 16 == 0) then shOf sh (.reg pa) else s
          | none => s
        | .sub, some pa, some pb, _ => match ptrAt pa, ptrAt pb with
          | some p, some q => if p.alloc == q.alloc && p.alloc ≥ firstId then (shOf sh (.reg pa)).join (shOf sh (.reg pb)) else s
          | _, _ => s
        | _, _, _, _ => s
      ⟨o, setD ts s, ms, out⟩
    | .fbin .fmul _ _ a b =>
      let sa := shOf sh a; let sb := shOf sh b
      let one (u v : Val) (su sv : Sh) : Shd := let m := mulSh su sv (isZeroF u) (isZeroF v); .one (if approx then m.approx else m)
      let s := match fetch regs a, fetch regs b with
        | .vec xs, .vec ys => .many ((xs.zip ys).zipIdx.map fun ((u, v), i) => one u v (sa.get i).summary (sb.get i).summary)
        | x, y => match sa, sb with | .one su, .one sv => one x y su sv | _, _ => one x y (sa.get 0).summary (sb.get 0).summary
      ⟨o, setD ts s, ms, out⟩
    | .fbin _ _ _ a b => ⟨o, setD ts (resSh line #[shOf sh a, shOf sh b] (res t') approx), ms, out⟩
    | .icmp pr _ a b =>
      let side (x : Opnd) : Option Opnd := match x with
        | .reg r => (mf.ptrSrc.get? r).bind fun (q, w) => if w ≥ 64 then some (.reg q) else none
        | .const (.int ..) => some x | .const _ => none
      let ops? : Option (Opnd × Opnd) := match fetch regs a, fetch regs b with
        | .ptr .., .ptr .. => some (a, b) | .vec _, _ | _, .vec _ => none
        | _, _ => match side a, side b with
          | some pa, some pb => if a matches .reg _ || b matches .reg _ then some (pa, pb) else none | _, _ => none
      let addr : Val → Option Ptr | .ptr _ q => some q | .int _ x => some ⟨0, x.toNat⟩ | _ => none
      let s := match ops? with
        | some (pa, pb) =>
          let s := resSh line #[shOf sh pa, shOf sh pb] (res t') approx
          match addr (fetch regs pa), addr (fetch regs pb) with
          | some x, some y => if addrExact env m' x y (pr == .eq || pr == .ne) then s else s.join (.one { lvl := .gen })
          | _, _ => s.join (.one { lvl := .gen })
        | none =>
          let s := resSh line #[shOf sh a, shOf sh b] (res t') approx
          match fetch regs a with | .vec es => if es.any (· matches .ptr ..) then s.join (.one { lvl := .gen }) else s | _ => s
      ⟨o, setD ts s, ms, out⟩
    | .fcmp _ _ _ a b => ⟨o, setD ts (resSh line #[shOf sh a, shOf sh b] (res t') approx), ms, out⟩
    | .fneg _ _ a => ⟨o, setD ts (resSh line #[shOf sh a] (res t') approx), ms, out⟩
    | .freeze a => ⟨o, setD ts (freezeSh (shOf sh a)), ms, out⟩
    | .select c a b _ => ⟨o, setD ts (selectSh (shOf sh c) (shOf sh a) (shOf sh b) (fetch regs c)), ms, out⟩
    | .cast op _ _ _ a _ =>
      let s := resSh line #[shOf sh a] (res t') approx
      let hasAllocPtr : Val → Bool
        | .ptr _ q => q.alloc ≥ firstId
        | .vec es => es.any (fun | .ptr _ q => q.alloc ≥ firstId | _ => false)
        | _ => false
      ⟨o, setD ts (if op == .ptrtoint && hasAllocPtr (fetch regs a) then s.join (.one { lvl := .gen }) else s), ms, out⟩
    | .gep _ fl base idx _ =>
      let s := resSh line (#[shOf sh base] ++ idx.map (shOf sh)) (res t') approx
      ⟨o, setD ts (gepInboundsSh env m' line pa.high (ins.hasInbounds fl) idx (res t') (fetch regs base) s), ms, out⟩
    | .load ty a _ =>
      let (out, taint) := addrUse false line pa (shOf sh a).summary out
      let s : Shd := match ptrOf? (fetch regs a), ltree env.layout 64 ty 0 with
        | some q, some lt => match ms.get? q.alloc with | some (cell, _) => loadSh cell q.alloc q.off.toNat line lt | none => .one { lvl := .both }
        | _, _ => .one { lvl := .both }
      ⟨o, setD ts (if taint then s.raise else s), ms, out⟩
    | .store ty v a _ =>
      let as := (shOf sh a).summary
      let (ms, mw) := addrTaint env mf regs sh pa a as ms
      let ts := ts.raiseMw mw
      let (out, taint) := addrUse true line pa as out
      let sv := let sv := shOf sh v; if taint || pa.high then sv.raise else sv
      match ptrOf? (fetch regs a), ltree env.layout 64 ty 0 with
      | some q, some lt => match ms.get? q.alloc with
        | some (_, sp) =>
          let size := match env.layout.info ty with | .ok i => i.size | .error _ => 0
          let rep := if (sp == 1 || sp == 2) && sv.summary.bad.isSome then reportable (env.extent? q.alloc) sp q.off size sv lt else none
          let (out, sv) := match rep with
            | some (s, unknown) =>
              let f := (Finding.use? line pa s .store).map fun f => if unknown then f.weaken else f
              (f.elim out out.push, Shd.one { lvl := .both })
            | none => (out, sv)
          ⟨o, ts, ms.modify q.alloc fun (cell, sp) => (storeSh sv q.off.toNat cell lt, sp), out⟩
        | none => ⟨o, ts, ms, out⟩
      | _, _ => ⟨o, ts, taintEverything ms, out⟩
    | .alloca .. =>
      let ms := match res t' with
        | .ptr _ q => match env.alloc? m' q.alloc with | some (size, sp) => ms.insert q.alloc (MemSh.new size false false, sp) | none => ms
        | _ => ms
      ⟨o, setD ts .exact, ms, out⟩
    | .call _ args => pushCallFrame args false pa ms 0
    | .ext name _ args =>
      if name == "airlean.indirect_call" then
        let fpSh := (shOf sh (args.getD 0 (.const unset))).summary
        let taintedPtr := !fpSh.isExact || fpSh.bad.isSome
        let (pa', ms, mw) : Path × MemShs × UInt8 :=
          if taintedPtr then (if pa.high then pa else { pc := some (t'.depth, none) }, taintEverything ms, 2) else (pa, ms, 0)
        pushCallFrame (args.extract 1 args.size) taintedPtr pa' ms mw
      else
      let (ms, mw) := callWrites env mf regs sh pa name args ms
      let ts := ts.raiseMw mw
      if ins.dst == 0 then ⟨o, ts, ms, out⟩
      else if isFma name && args.size == 3 then
        let s := fmaSh (shOf sh args[0]!) (shOf sh args[1]!) (shOf sh args[2]!) (fetch regs args[0]!) (fetch regs args[1]!)
        ⟨o, setD ts (if approx then s.approx else s), ms, out⟩
      else if name.startsWith simdMatrix then
        ⟨o, setD ts (matrixSh line name ((args[0]?.map (shOf sh)).getD .exact) (res t')), ms, out⟩
      else ⟨o, setD ts (resSh line (args.map (shOf sh)) (res t') approx), ms, out⟩
    | .br e => ⟨o, jump t' (some e) ts, ms, out⟩
    | .condbr _ te fe => branch t' [te, fe]
    | .switch _ d cs => branch t' (d :: cs.toList.map (·.2))
    | .ret v =>
      let s := let s := (v.map (shOf sh)).getD .exact; if pa.high then s.raise else s
      let pa' := pa.ret depth
      match ts.stack with
      | caller :: rest => ⟨o, { regs := if dst == 0 then caller else caller.setIfInBounds dst (writeSh pa' s), stack := rest, path := pa' }, ms, out⟩
      | [] => ⟨o, { ts with path := pa' }, ms, out⟩
    | .extractelement v i _ =>
      let n := match fetch regs v with | .vec es => es.size | _ => 0
      ⟨o, setD ts (extractElementSh line (shOf sh v) (shOf sh i) n (fetch regs i)), ms, out⟩
    | .insertelement v e i _ =>
      let n := match fetch regs v with | .vec es => es.size | _ => 0
      ⟨o, setD ts (insertElementSh line (shOf sh v) (shOf sh e) (shOf sh i) n (fetch regs i)), ms, out⟩
    | .shufflevector a b mask _ =>
      let n := match fetch regs a with | .vec es => es.size | _ => 0
      ⟨o, setD ts (shuffleSh line (shOf sh a) (shOf sh b) n mask), ms, out⟩
    | .extractvalue a idx => ⟨o, setD ts (extractValueSh (shOf sh a) idx), ms, out⟩
    | .insertvalue a e idx => ⟨o, setD ts (insertValueSh (shOf sh a) (shOf sh e) (fetch regs a) idx), ms, out⟩
    | _ => ⟨o, ts, ms, out⟩

def mstep (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding) : MRes σ :=
  let ins := (p.fns.getD t.fn default).code.getD t.pc default
  match (mp.fns[t.fn]?).getD none with
  | none => ⟨.stop (.fault (.unsupported "monitor: a function without a CFG") ins.line) t m (), ts, ms, out⟩
  | some mf =>
    let c := fastLvl mf t.regs ts ins.op
    if c < 4 then mfast env ops p t m ts ms out ins (codeLvl c) else
    match ins.op with
    | .br _ | .condbr .. | .switch .. | .ret _ => mslow env ops p true mf t m ts ms out ins
    | _ => mslow env ops p false mf t m ts ms out ins

end

/-! ## Uninitialised threadgroup reads -/

def Finding.tgUninit? (tg : Nat → Bool) (f : Finding) : Option (Nat × Nat × Nat) :=
  match f.basis with
  | .use _ s _ => match s.bad with | some b => if b.kind == .uninit then b.loc.filter (tg ·.1) else none | none => none
  | _ => none

def tgAccess? (L : Layout) (ms : MemShs) (regs : Array Val) : POp → Array (Nat × Nat × Nat × Bool)
  | .load ty a _ => (go a ((L.info ty).toOption.map (·.size)) false).toArray
  | .store ty _ a _ => (go a ((L.info ty).toOption.map (·.size)) true).toArray
  | .ext name _ as =>
    let n : Option Nat := match fetch regs (as.getD 2 (.const unset)) with | .int _ v => some v.toNat | _ => none
    if name.startsWith "llvm.memset" then (go (as.getD 0 (.const unset)) n true).toArray
    else if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" then
      (go (as.getD 1 (.const unset)) n false).toArray ++ (go (as.getD 0 (.const unset)) n true).toArray
    else #[]
  | _ => #[]
where
  go (a : Opnd) (n : Option Nat) (w : Bool) : Option (Nat × Nat × Nat × Bool) := do
    let q ← ptrOf? (fetch regs a); let (_, sp) ← ms.get? q.alloc; let n ← n
    if sp != 3 || q.off < 0 || n == 0 then none else some (q.alloc, q.off.toNat, n, w)

structure Races where
  cur : Std.HashMap (Nat × Nat) (Array (Nat × Nat × Bool)) := {}
  raced : Std.HashSet (Nat × Nat) := {}
  deriving Inhabited

def Races.access (r : Races) (th id off n : Nat) (w : Bool) : Races := Id.run do
  if n == 0 then return r
  let ⟨cur, raced⟩ := r; let mut cur := cur; let mut raced := raced
  for wd in [off / 4 : (off + n - 1) / 4 + 1] do
    let lo := max off (wd * 4); let hi := min (off + n) (wd * 4 + 4)
    let m := (2 ^ (hi - lo) - 1) * 2 ^ (lo - wd * 4)
    let es := cur.getD (id, wd) #[]
    cur := cur.erase (id, wd)
    if es.any fun (t, m', w') => t != th && m &&& m' != 0 && (w || w') then raced := raced.insert (id, wd)
    let es := match es.findIdx? fun (t, _, w') => t == th && w' == w with
      | some i => es.modify i fun (t, m', w') => (t, m' ||| m, w') | none => es.push (th, m, w)
    cur := cur.insert (id, wd) es
  return ⟨cur, raced⟩

def Races.barrier (r : Races) : Races := { r with cur := {} }

def Races.hit (r : Races) (id off n : Nat) : Bool :=
  if n == 0 then false
  else (List.range ((off + n - 1) / 4 + 1 - off / 4)).any fun i => r.raced.contains (id, off / 4 + i)

end AIRLean.Sem.Monitor
