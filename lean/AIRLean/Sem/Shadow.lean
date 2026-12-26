import AIRLean.IR.Syntax
import AIRLean.IR.CFG
import AIRLean.Sem.Value
import Std.Data.HashMap
import AIRLean.Sem.PagedDefs

/-!
# The taint monitor's shadows and transfer functions

Scalar/tree shadows (`Lvl`, `Kind`, `Bad`, `Sh`, `Shd`), byte-state bitmaps (`MemSh`, `ShOverlay`),
static function region/root info (`FnInfo`), and path taint (`Path`).
-/

namespace AIRLean.Sem.Shadow
open AIRLean.IR

/-! ## Levels and poison-like values -/

inductive Lvl where
  | exact | apx | gen | both
  deriving Repr, DecidableEq, Inhabited

def Lvl.join : Lvl → Lvl → Lvl
  | .exact, b => b
  | a, .exact => a
  | .apx, .apx => .apx
  | .gen, .gen => .gen
  | _, _ => .both

def Lvl.isGen : Lvl → Bool
  | .gen | .both => true | _ => false

def Lvl.isApx : Lvl → Bool
  | .apx | .both => true | _ => false

inductive Kind where
  | overflow | undef | gepOob | uninit | inactive | stale | race
  deriving Repr, DecidableEq, Inhabited

def Kind.keptByFreeze : Kind → Bool
  | .inactive | .stale | .race => true
  | _ => false

def Kind.garbage : Kind → Bool
  | .uninit | .inactive | .stale => true | _ => false

def Kind.varies : Kind → Bool
  | .overflow | .gepOob => false | _ => true

structure Bad where
  kind : Kind
  line : Nat
  taint : Bool := false
  part : Option (UInt64 × UInt64) := none
  loc : Option (Nat × Nat × Nat) := none
  zero : Bool := false
  deriving Repr, Inhabited, BEq

structure Sh where
  lvl : Lvl := .exact
  bad : Option Bad := none
  deriving Repr, Inhabited, BEq

def Sh.isExact (s : Sh) : Bool := s.lvl == .exact

def Sh.bitsExact (s : Sh) : Bool := s.lvl == .exact && s.bad.all fun b => !b.kind.varies && !b.taint

def Bad.comb (x : Bad) (o : Sh) : Bad :=
  { x with part := none, taint := x.taint || o.lvl != .exact || (o.bad.map (·.taint)).getD false }

def Sh.join (a b : Sh) : Sh :=
  if b.lvl == .exact && b.bad.isNone && a.bad.all (·.part.isNone) then a
  else if a.lvl == .exact && a.bad.isNone && b.bad.all (·.part.isNone) then b
  else
  let lost : Bool := match a.bad, b.bad with
    | some x, some y => y.kind.varies && !x.kind.varies && !x.taint && !y.taint &&
        a.lvl == .exact && b.lvl == .exact
    | _, _ => false
  ⟨if lost then .gen else a.lvl.join b.lvl, match a.bad, b.bad with
    | some x, _ => some (x.comb b) | none, some y => some (y.comb a) | none, none => none⟩

def Sh.raise (s : Sh) : Sh := { lvl := .both, bad := s.bad.map ({ · with taint := true }) }

def Sh.approx (s : Sh) : Sh := { lvl := s.lvl.join .apx, bad := s.bad.map ({ · with taint := true }) }

inductive Shd where
  | one (x : Sh) | many (xs : Array Shd)
  deriving Repr, Inhabited

def Shd.exact : Shd := .one {}

def Shd.summary : Shd → Sh
  | .one x => x | .many xs => xs.attach.foldl (fun a ⟨x, _⟩ => a.join x.summary) {}

def Shd.map (f : Sh → Sh) : Shd → Shd
  | .one x => .one (f x) | .many xs => .many (xs.attach.map fun ⟨x, _⟩ => x.map f)

def Shd.raise : Shd → Shd := Shd.map Sh.raise
def Shd.approx : Shd → Shd := Shd.map Sh.approx

def Shd.get (s : Shd) (i : Nat) : Shd := match s with
  | .one _ => s | .many xs => xs[i]?.getD .exact

def Shd.isExact : Shd → Bool
  | .one x => x.isExact | .many xs => xs.attach.all fun ⟨x, _⟩ => x.isExact

def Shd.clean : Shd → Bool
  | .one x => x.lvl == .exact && x.bad.isNone | .many xs => xs.attach.all fun ⟨x, _⟩ => x.clean

def Shd.join : Shd → Shd → Shd
  | .one a, .one b => .one (a.join b)
  | .many xs, .one b => .many (xs.attach.map fun ⟨x, _⟩ => x.join (.one b))
  | .one a, .many ys => .many (ys.attach.map fun ⟨y, _⟩ => (Shd.one a).join y)
  | .many xs, .many ys => .many ((xs.attach.zip ys).map fun (⟨x, _⟩, y) => x.join y)
termination_by a b => (sizeOf a, sizeOf b)

/-! ## Value instructions -/

def kindOf : Val → Option Kind
  | .poison _ => some .overflow | .undef _ => some .undef | _ => none

def markNew (line : Nat) : Shd → Val → Shd
  | .one x, v => match x.bad, kindOf v with
    | none, some k => .one { x with bad := some { kind := k, line, taint := x.lvl != .exact } }
    | _, _ => match v with
      | .vec es | .agg es =>
        if es.any (kindOf · |>.isSome) then .many (es.attach.map fun ⟨e, _⟩ => markNew line (.one x) e) else .one x
      | _ => .one x
  | .many xs, .vec es | .many xs, .agg es => .many ((xs.attach.zip es).map fun (⟨x, _⟩, e) => markNew line x e)
  | s, _ => s
termination_by s v => (sizeOf s, sizeOf v)

def opSh (line : Nat) (args : Array Shd) (res : Val) (approx : Bool := false) : Shd :=
  let j := args.foldl Shd.join .exact
  markNew line (if approx then j.approx else j) res

def selectSh (c t f : Shd) (cv : Val) : Shd :=
  let pick (sc : Sh) (b : Bool) (st sf : Shd) : Shd :=
    match sc.bad with
    | some bd => if !bd.kind.varies && !bd.taint then (Shd.one sc).join (if b then st else sf) else .one sc
    | none => (if b then st else sf).join (.one { sc with bad := none })
  match cv, c with
  | .int _ x, .one sc => pick sc (x != 0) t f
  | .vec es, c => .many (es.mapIdx fun i e =>
      let sc := (c.get i).summary
      match e with | .int _ x => pick sc (x != 0) (t.get i) (f.get i) | _ => .one sc.raise)
  | _, c => (t.join f).join (.one c.summary)

def freezeSh : Shd → Shd :=
  Shd.map fun x => match x.bad with
    | some b => if b.kind.keptByFreeze then x else { lvl := .both } | none => x

def mulSh (x y : Sh) (xz yz : Bool) : Sh :=
  let garb (s : Sh) := match s.bad with | some b => s.lvl == .exact && b.kind.garbage | none => false
  let note (s : Sh) : Sh := match s.bad with
    | some b => if b.taint then s else { s with bad := some { b with zero := true } } | none => s
  if x.lvl == .exact && x.bad.isNone && xz && garb y then { (note y).raise with lvl := .gen }
  else if y.lvl == .exact && y.bad.isNone && yz && garb x then { (note x).raise with lvl := .gen }
  else x.join y

def extractElementSh (line : Nat) (v i : Shd) (n : Nat) (iv : Val) : Shd :=
  let si := i.summary
  match iv with
  | .int _ k =>
    if k.toNat < n then (v.get k.toNat).join (.one si)
    else .one { lvl := si.lvl, bad := some { kind := .undef, line, taint := !si.bitsExact } }
  | _ => .one (si.join v.summary)

def insertElementSh (line : Nat) (v e i : Shd) (n : Nat) (iv : Val) : Shd :=
  let si := i.summary
  match iv with
  | .int _ k =>
    if k.toNat < n then
      if !si.bitsExact then
        .one ((v.join e).summary.join (if si.lvl == .exact then { si with lvl := .gen } else si))
      else if v.clean && e.clean && si.bad.isNone then .exact else
      .many ((Array.range n).map fun j =>
        if j == k.toNat then e.join (.one si)
        else if si.bad.isSome then (v.get j).join (.one si) else v.get j)
    else .many (Array.replicate n (.one { lvl := si.lvl, bad := some { kind := .undef, line, taint := !si.bitsExact } }))
  | _ => .one (si.join (v.join e).summary)

def shuffleLaneClean (a b : Shd) (n : Nat) (mask : Array (Option Nat)) : Bool :=
  let (ca, cb) := (a.clean, b.clean)
  mask.all fun | some j => if j < n then ca || (a.get j).clean else cb || (b.get (j - n)).clean | none => false

def shuffleShGen (line : Nat) (a b : Shd) (n : Nat) (mask : Array (Option Nat)) : Shd :=
  if shuffleLaneClean a b n mask then .exact else
  let u : Shd := .one { bad := some { kind := .undef, line } }
  .many (mask.map fun | some j => if j < n then a.get j else b.get (j - n) | none => u)

def shuffleSh (line : Nat) (a b : Shd) (n : Nat) (sh : Shuf) : Shd :=
  let mask := sh.mask
  if shuffleLaneClean a b n mask then .exact else
  let u : Shd := .one { bad := some { kind := .undef, line } }
  let sz := mask.size
  let base : Option (Array Shd) :=
    if !(sh.inRange && n == sh.n1) then none
    else if sh.keep == 1 then match b with
      | .many ys => if ys.size == sz then some ys else none | .one _ => some (Array.replicate sz b)
    else if sh.keep == 2 then match a with
      | .many xs => if xs.size == sz then some xs else none | .one _ => some (Array.replicate sz a)
    else some (Array.replicate sz u)
  match base with
  | some base => .many (sh.sets.foldl (fun out (i, m) => out.set! i (match m with
      | some j => if j < n then a.get j else b.get (j - n) | none => u)) base)
  | none => shuffleShGen line a b n mask

def extractValueSh (agg : Shd) : List Nat → Shd
  | [] => agg | i :: is => extractValueSh (agg.get i) is

def insertValueSh (agg elt : Shd) (v : Val) : List Nat → Shd
  | [] => elt
  | i :: is =>
    let es := match v with | .agg es => es | _ => #[]
    let xs := match agg with | .many xs => xs | .one _ => Array.replicate es.size agg
    .many (xs.modify i fun x => insertValueSh x elt (es.getD i default) is)

/-! ## Memory -/

def fInit : UInt8 := 1
def fGen : UInt8 := 2
def fApx : UInt8 := 4
def fBad : UInt8 := 8
def fStale : UInt8 := 16

def fillBytesGo (n : Nat) (b : ByteArray) : ByteArray :=
  if _h : 0 < b.size ∧ b.size < n then fillBytesGo n (b.copySlice 0 b b.size (min b.size (n - b.size))) else b
termination_by n - b.size
decreasing_by
  have : b.size < (b.copySlice 0 b b.size (min b.size (n - b.size))).size := by
    simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract] at _h ⊢; omega
  omega

def fillBytes (v : UInt8) (n : Nat) : ByteArray :=
  if n == 0 then .empty else fillBytesGo n (ByteArray.mk #[v])

@[inline] def byteAt (st : ByteArray) (i : Nat) : UInt8 := if h : i < st.size then st[i] else 0

private theorem usize_succ_toNat {i stop : USize} (h : i < stop) : (i + 1).toNat = i.toNat + 1 := by
  have h1 := USize.lt_iff_toNat_lt.1 h; have h2 := USize.toNat_lt_size stop
  have h3 : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ System.Platform.numBits)]
  exact Nat.mod_eq_of_lt (by omega)

def scanGo (st : @& ByteArray) (i stop : USize) (acc : UInt32) : UInt32 :=
  if h : i < stop ∧ i.toNat < st.size then
    let x := (st.uget i h.2).toUInt32
    scanGo st (i + 1) stop ((acc ||| x) &&& ((0xFF : UInt32) ||| (x <<< 8)))
  else acc
termination_by stop.toNat - i.toNat
decreasing_by have := USize.lt_iff_toNat_lt.1 h.1; have := usize_succ_toNat h.1; omega

def scanBytes (st : ByteArray) (i stop : Nat) (acc : UInt32) : UInt32 :=
  if i < stop then
    let acc := if stop ≤ st.size then acc else acc &&& 0xFF
    if i < st.size then scanGo st i.toUSize (min stop st.size).toUSize acc else acc
  else acc

def setGo (st : ByteArray) (i stop : USize) (keep set : UInt8) : ByteArray :=
  if h : i < stop ∧ i.toNat < st.size then
    setGo (st.uset i ((st.uget i h.2 &&& keep) ||| set) h.2) (i + 1) stop keep set
  else st
termination_by stop.toNat - i.toNat
decreasing_by have := USize.lt_iff_toNat_lt.1 h.1; have := usize_succ_toNat h.1; omega

def setBlocks (st : ByteArray) (i stop : Nat) (keep set px : UInt8) (pat fill : ByteArray) : ByteArray :=
  if i + 4096 ≤ stop then
    let x := byteAt st i
    let (px, pat, fill) := if x == px then (px, pat, fill)
      else (x, fillBytes x 4096, fillBytes ((x &&& keep) ||| set) 4096)
    let st := if st.extract i (i + 4096) == pat then fill.copySlice 0 st i 4096
      else setGo st i.toUSize (i + 4096).toUSize keep set
    setBlocks st (i + 4096) stop keep set px pat fill
  else setGo st i.toUSize stop.toUSize keep set
termination_by stop - i
decreasing_by omega

def setBytes (st : ByteArray) (i stop : Nat) (keep set : UInt8) : ByteArray :=
  let stop := min stop st.size
  if i < stop then
    if stop - i < 16384 then setGo st i.toUSize stop.toUSize keep set
    else let x := byteAt st i
      setBlocks st i stop keep set x (fillBytes x 4096) (fillBytes ((x &&& keep) ||| set) 4096)
  else st

#guard
  let st := ((fillBytes 1 50000).set! 9000 9).set! 20000 3
  setBytes st 5 49001 0xF0 6 == setGo st 5 49001 0xF0 6 &&
    setBytes st 0 50000 fBad 7 == setGo st 0 50000 fBad 7 &&
    (setBytes st 4096 70000 0 2).size == 50000

def pagedScan (p : Paged) (lo hi : Nat) (acc : UInt32) : UInt32 :=
  if lo < hi then
    let acc := if hi ≤ p.size then acc else acc &&& 0xFF
    (Paged.segs p.page lo (min hi p.size)).foldl (fun acc (k, a, b) => scanBytes (p.cur k) a b acc) acc
  else acc

def pagedSet (p : Paged) (lo hi : Nat) (keep set : UInt8) : Paged :=
  let p := p.touchRange lo hi
  if p.over then p else
  (Paged.segs p.page lo (min hi p.size)).foldl (fun p (k, a, b) => p.modify k (setBytes · a b keep set)) p

def ovPage : Nat := 4096

structure ShOverlay where
  pages : Std.HashMap Nat ByteArray := {}
  ranges : Array (Nat × Nat) := #[]
  deriving Inhabited

@[inline] def ovByte (st : ByteArray) (ov : ShOverlay) (i : Nat) : UInt8 :=
  match ov.pages.get? (i / ovPage) with | some pg => byteAt pg (i % ovPage) | none => byteAt st i

def ovScan (st : ByteArray) (ov : ShOverlay) (lo hi : Nat) (acc : UInt32) : UInt32 :=
  if lo < hi then
    let acc := if hi ≤ st.size then acc else acc &&& 0xFF
    let stop := min hi st.size
    if lo ≥ stop then acc else
    let p0 := lo / ovPage; let p1 := (stop - 1) / ovPage
    if p0 == p1 then
      match ov.pages.get? p0 with
      | some pg => scanBytes pg (lo - p0 * ovPage) (stop - p0 * ovPage) acc
      | none => scanBytes st lo stop acc
    else Id.run do
      let mut acc := acc
      for p in [p0 : p1 + 1] do
        let pLo := p * ovPage; let a := max lo pLo; let b := min stop (pLo + ovPage)
        acc := match ov.pages.get? p with
          | some pg => scanBytes pg (a - pLo) (b - pLo) acc | none => scanBytes st a b acc
      return acc
  else acc

def ovSetRange (st : ByteArray) (ov : ShOverlay) (lo hi : Nat) (keep set : UInt8) : ShOverlay := Id.run do
  let stop := min hi st.size
  if lo ≥ stop then return ov
  let ⟨pages, ranges⟩ := ov
  let mut pages := pages
  for p in [lo / ovPage : (stop - 1) / ovPage + 1] do
    let pLo := p * ovPage; let pHi := min (pLo + ovPage) st.size
    let pg := match pages.get? p with | some pg => pg | none => st.extract pLo pHi
    pages := (pages.erase p).insert p (setBytes pg (max lo pLo - pLo) (min stop pHi - pLo) keep set)
  let ranges := match ranges.back? with
    | some (a, b) => if lo ≤ b && a ≤ stop then ranges.set! (ranges.size - 1) (min a lo, max b stop)
      else ranges.push (lo, stop)
    | none => ranges.push (lo, stop)
  return { pages, ranges }

structure MemSh where
  size : Nat
  st : ByteArray
  bads : Std.HashMap Nat Bad := {}
  pg : Option Paged := none
  ov : Option ShOverlay := none
  deriving Inhabited

def MemSh.new (size : Nat) (init gen : Bool) : MemSh :=
  { size, st := fillBytes ((if init then fInit else 0) ||| (if gen then fGen else 0)) ((size + 63) / 64 * 64) }

@[inline] def MemSh.byte (m : MemSh) (i : Nat) : UInt8 :=
  match m.pg, m.ov with
  | none, none => byteAt m.st i | some p, _ => p.get i | none, some ov => ovByte m.st ov i

@[inline] def MemSh.scan (m : MemSh) (lo hi : Nat) (acc : UInt32) : UInt32 :=
  match m.pg, m.ov with
  | none, none => scanBytes m.st lo hi acc | some p, _ => pagedScan p lo hi acc | none, some ov => ovScan m.st ov lo hi acc

def MemSh.setRange (m : MemSh) (lo hi : Nat) (keep set : UInt8) : MemSh :=
  match m.pg, m.ov with
  | none, none => let (st, m) := (m.st, { m with st := .empty }); { m with st := setBytes st lo hi keep set }
  | some p, _ => let m := { m with pg := none }; { m with pg := some (pagedSet p lo hi keep set) }
  | none, some ov => let m := { m with ov := none }; { m with ov := some (ovSetRange m.st ov lo hi keep set) }

def MemSh.setBits (m : MemSh) (off n : Nat) (f : UInt8) (v : Bool) : MemSh :=
  m.setRange off (off + n) (if v then 0xFF else ~~~f) (if v then f else 0)

def MemSh.anyIn (m : MemSh) (off n : Nat) (f : UInt8) : Bool :=
  (m.scan off (off + n) 0xFF00).toUInt8 &&& f != 0

def MemSh.withExtent (m : MemSh) (lo hi : Nat) : MemSh :=
  let m := m.setBits 0 (if m.pg.isSome then m.size else m.st.size) fStale false
  (m.setBits 0 lo fStale true).setBits hi (m.size - hi) fStale true

def MemSh.load (m : MemSh) (off n line : Nat) (int : Bool := false) : Sh :=
  let acc := m.scan off (off + n) 0xFF00; let any := acc.toUInt8; let all := (acc >>> 8).toUInt8
  let lvl := (if any &&& fGen != 0 then Lvl.gen else .exact).join (if any &&& fApx != 0 then .apx else .exact)
  if any &&& fBad != 0 then
    let b := (List.range n).findSome? fun i => if m.byte (off + i) &&& fBad != 0 then m.bads.get? (off + i) else none
    { lvl, bad := b.map fun b => { b with part := none } }
  else if any &&& fStale != 0 then { lvl, bad := some { kind := .stale, line } }
  else if n == 0 || all &&& fInit != 0 then { lvl }
  else
    let part : Option (UInt64 × UInt64) :=
      if int && n ≤ 8 && any &&& fInit != 0 then
        some ((List.range n).foldl (fun (u, t) i =>
          let sh := (8 * i).toUInt64; let x := m.byte (off + i)
          ((if x &&& fInit != 0 then u else u ||| (0xFF <<< sh)),
           (if x &&& (fGen ||| fApx) != 0 then t ||| (0xFF <<< sh) else t))) (0, 0))
      else none
    { lvl, bad := some { kind := .uninit, line, part } }

def MemSh.store (m : MemSh) (off n : Nat) (s : Sh) : MemSh :=
  let (bads, m) := (m.bads, { m with bads := {} })
  let bads := match s.bad with
    | some b => (List.range n).foldl (fun h i => h.insert (off + i) b) bads
    | none => if (m.scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0 then
        (List.range n).foldl (fun h i => h.erase (off + i)) bads else bads
  let x := fInit ||| (if s.lvl.isGen then fGen else 0) ||| (if s.lvl.isApx then fApx else 0) |||
    (if s.bad.isSome then fBad else 0)
  { m.setRange off (off + n) 0 x with bads }

def MemSh.taint (m : MemSh) (off n : Nat) : MemSh :=
  let off := min off m.size; let n := min n (m.size - off)
  let hasBad := m.anyIn off n fBad
  let (bads, m) := (m.bads, { m with bads := {} })
  let bads := if hasBad then
      bads.fold (fun h k b => h.insert k (if off ≤ k && k < off + n then { b with taint := true } else b)) {}
    else bads
  { m.setRange off (off + n) fBad (fInit ||| fGen ||| fApx) with bads }

def MemSh.taintAll (m : MemSh) : MemSh := m.taint 0 m.size

def MemSh.exactIn (m : MemSh) (off n : Nat) : Bool :=
  let acc := m.scan off (off + n) 0xFF00
  (n == 0 || (acc >>> 8).toUInt8 &&& fInit != 0) && acc.toUInt8 &&& (fGen ||| fApx ||| fBad ||| fStale) == 0

def MemSh.readsTainted (m : MemSh) (off n : Nat) : Bool :=
  (List.range n).any fun i =>
    let x := m.byte (off + i)
    x &&& (fGen ||| fApx) != 0 && x &&& fInit != 0 && x &&& (fBad ||| fStale) == 0

/-! ## Static function info -/

inductive Root where
  | param (i : Nat) | global (name : String)
  deriving Repr, DecidableEq, Inhabited, Hashable

structure Desc where
  ptr : Option Value
  bytes : Option Nat
  exactOK : Bool
  chain : Array Nat := #[]
  leaves : Array Nat := #[]
  roots : Option (Array Root)
  deriving Repr, Inhabited

def tySize? : Ty → Option Nat
  | .int b => some ((b + 7) / 8) | .float k => some (k.bits / 8) | .ptr _ _ => some 8
  | .vec n e | .arr n e => (tySize? e).map (n * ·) | _ => none

def valTy : Value → Ty
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t | .agg t _ | .cexpr t _ => t | .md _ => .void

def writeTargets (m : Module) (i : Instr) : List (Option Value × Option Nat) :=
  let size (t : Ty) := tySize? (m.resolve t)
  match i.op with
  | .store v p _ | .atomicrmw _ p v _ => [(some p, size (valTy v))]
  | .cmpxchg p c _ _ _ _ => [(some p, size (valTy c))]
  | .call callee _ args _ =>
    if (m.function? callee).any (!·.isDecl) || callee == "airlean.indirect_call" then [(none, none)]
    else if callee.startsWith "llvm.lifetime" || isReadOnly callee then []
    else if callee.startsWith "llvm.memcpy" || callee.startsWith "llvm.memmove" ||
        callee.startsWith "llvm.memset" then
      match args with
      | p :: _ :: n :: _ => [(some p, match n with | .int _ k => some k.toNat | _ => none)]
      | _ => [(none, none)]
    else
      let ptrs := args.filter fun
        | .global .. => true | a => match m.resolve (valTy a) with | .ptr .. => true | _ => false
      match ptrs with
      | p :: ps =>
        if callee.startsWith "air.atomic." then
          let t := match m.resolve i.ty with | .void => (args[1]?.map valTy).getD .void | t => t
          (some p, size t) :: ps.map fun p => (some p, none)
        else if callee.startsWith "air.store.system_coherent." ||
            callee.startsWith "air.store.device_coherent." then
          (some p, size ((args[0]?.map valTy).getD .void)) :: ps.map fun p => (some p, none)
        else ptrs.map fun p => (some p, none)
      | [] => []
  | _ => []
where
  isReadOnly (n : String) : Bool :=
    ((n.splitOn ".").flatMap (·.splitOn "_")).contains "load" ||
      ["air.read_texture", "air.sample_texture", "air.gather_texture", "air.is_null_texture",
       "air.fence_texture"].any (n.startsWith ·) ||
      (n.startsWith "air.get_" && ((n.drop 8).toString.splitOn "_texture").length > 1)

structure FnInfo where
  regs : Std.HashMap String Nat
  nregs : Nat
  graph : IR.CFG.Graph
  regions : Array (Array Bool × Option Nat)
  bdefs : Array (Array Nat)
  phiDsts : Array (Array Nat)
  roots : Array (Option (Array Root))
  deriving Inhabited

def FnInfo.reg? (fi : FnInfo) (v : Value) : Option Nat := match v with
  | .local n _ => fi.regs.get? n | _ => none

def rootsOfAt (regs : Std.HashMap String Nat) (roots : Array (Option (Array Root)))
    (nparams : Nat) (v : Value) : Option (Array Root) :=
  match v with
  | .global n _ | .cexpr _ (.gep _ _ (.global n _) _) | .cexpr _ (.cast _ (.global n _)) => some #[.global n]
  | .local n _ => match regs.get? n with
    | some r => if r < nparams then some #[.param r] else (roots[r]?).getD none | none => none
  | .null _ => some #[]
  | _ => none

def FnInfo.rootsOf (fi : FnInfo) (nparams : Nat) (v : Value) : Option (Array Root) :=
  rootsOfAt fi.regs fi.roots nparams v

def unionRoots (a b : Option (Array Root)) : Option (Array Root) := do
  let a ← a; let b ← b
  return b.foldl (fun acc x => if acc.contains x then acc else acc.push x) a

def computeRoots (f : Function) (regs : Std.HashMap String Nat) (nregs : Nat) :
    Array (Option (Array Root)) := Id.run do
  let np := f.params.length
  let mut rt : Array (Option (Array Root)) := Array.replicate nregs none
  let mut defs : Array (Nat × Op) := #[]
  for b in f.blocks do
    for i in b.instrs do
      if let some n := i.res then
        if let some r := regs.get? n then
          match i.op with
          | .gep .. | .cast .bitcast .. | .cast .addrspacecast .. | .select .. | .phi .. =>
            rt := rt.set! r (some #[]); defs := defs.push (r, i.op)
          | _ => pure ()
  let get (rt : Array (Option (Array Root))) (v : Value) := rootsOfAt regs rt np v
  let mut changed := true; let mut fuel := nregs + 2
  while changed && fuel > 0 do
    changed := false; fuel := fuel - 1
    for (r, op) in defs do
      let new := match op with
        | .gep _ b _ | .cast _ b _ => get rt b
        | .select _ t e => unionRoots (get rt t) (get rt e)
        | .phi inc => inc.foldl (fun acc (v, _) => unionRoots acc (get rt v)) (some #[])
        | _ => none
      let new := unionRoots (rt[r]!) new
      if (new.map (·.size)) != (rt[r]!.map (·.size)) then rt := rt.set! r new; changed := true
  if changed then return Array.replicate nregs none
  return rt

def FnInfo.build (f : Function) : Option FnInfo := do
  let mut regs : Std.HashMap String Nat := {}; let mut n := 0
  for p in f.params do regs := regs.insert p.name n; n := n + 1
  let mut bdefs : Array (Array Nat) := #[]; let mut phiDsts : Array (Array Nat) := #[]
  for b in f.blocks do
    let mut ds := #[]; let mut ps := #[]
    for i in b.instrs do
      if let some r := i.res then
        regs := regs.insert r n; ds := ds.push n
        if let .phi _ := i.op then ps := ps.push n
        n := n + 1
    bdefs := bdefs.push ds; phiDsts := phiDsts.push ps
  let g ← IR.CFG.graph f
  return { regs, nregs := n, graph := g, regions := IR.CFG.regions g (IR.CFG.exits f), bdefs, phiDsts,
           roots := computeRoots f regs n }

def FnInfo.regionRegs (fi : FnInfo) (bb : Nat) : Array Nat := Id.run do
  let (inR, _) := fi.regions[bb]!; let mut out := #[]
  for h : x in [0:inR.size] do if inR[x] then out := out ++ fi.bdefs[x]!
  return out

def pureOperands : Op → Option (List Value)
  | .gep _ b idx => some (b :: idx)
  | .cast op v _ => if [CastOp.bitcast, .addrspacecast, .zext, .sext, .trunc].contains op then some [v] else none
  | .bin op a b => if [BinOp.add, .sub, .mul, .shl, .lshr, .ashr, .and, .or, .xor].contains op then some [a, b] else none
  | .select c t f => some [c, t, f]
  | _ => none

private def FnInfo.chainAux (fuel : Nat) (fi : FnInfo) (defs : Std.HashMap Nat Op) (rr : Array Nat)
    (v : Value) (acc : Array Nat × Array Nat) : Option (Array Nat × Array Nat) := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let some r := fi.reg? v | return acc
    if acc.1.contains r || acc.2.contains r then return acc
    if !rr.contains r then return (acc.1, acc.2.push r)
    let xs ← (defs.get? r).bind pureOperands
    if acc.1.size ≥ 1024 then none
    let (c, l) ← xs.foldlM (fun acc x => fi.chainAux fuel defs rr x acc) acc
    return (c.push r, l)

def FnInfo.chain (fi : FnInfo) (defs : Std.HashMap Nat Op) (rr : Array Nat) (v : Value) :
    Option (Array Nat × Array Nat) := fi.chainAux 10000 defs rr v (#[], #[])

def FnInfo.regionWrites (fi : FnInfo) (m : Module) (f : Function) (bb : Nat) : Array Desc := Id.run do
  let (inR, _) := fi.regions[bb]!; let rr := fi.regionRegs bb; let np := f.params.length
  let mut defs : Std.HashMap Nat Op := {}
  for h : x in [0:inR.size] do
    if inR[x] then
      for i in f.blocks[x]!.instrs do
        if let some r := i.res.bind fi.regs.get? then defs := defs.insert r i.op
  let mut out := #[]
  for h : x in [0:inR.size] do
    if inR[x] then
      for i in f.blocks[x]!.instrs do
        for (p, n) in writeTargets m i do
          let d : Desc := { ptr := p, bytes := n, exactOK := false, roots := p.bind (fi.rootsOf np) }
          out := out.push <| match p with
            | some v => match fi.reg? v with
              | some r => if !rr.contains r then { d with exactOK := true } else
                match fi.chain defs rr v with
                | some (chain, leaves) => { d with exactOK := true, chain, leaves } | none => d
              | none => { d with exactOK := true }
            | none => d
  return out

/-! ## Path taint -/

structure Path where
  pc : Option (Nat × Option Nat) := none
  deriving Repr, Inhabited

def Path.high (p : Path) : Bool := p.pc.isSome
def Path.write (p : Path) (s : Shd) : Shd := if p.high then s.raise else s

def Path.branch (p : Path) (fi : FnInfo) (depth bb : Nat) (c : Sh) : Path × Bool :=
  if p.high || (c.isExact && c.bad.isNone) then (p, false)
  else ({ pc := some (depth, (fi.regions[bb]?.map (·.2)).getD none) }, true)

def Path.arrive (p : Path) (depth t : Nat) : Path :=
  match p.pc with | some (d, some j) => if d == depth && j == t then {} else p | _ => p

def Path.ret (p : Path) (depth : Nat) : Path :=
  match p.pc with | some (d, _) => if d == depth then {} else p | none => p

end AIRLean.Sem.Shadow
