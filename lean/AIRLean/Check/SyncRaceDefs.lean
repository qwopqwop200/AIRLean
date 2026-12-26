import AIRLean.Check.Race
import AIRLean.Check.RelaxedDefs
import Std.Data.HashSet

namespace AIRLean.Check.SyncRace
open AIRLean.Check.Race (Acc Pair Claim flagsCover)
open AIRLean.Check.Relaxed (isRel isAcq)
open AIRLean.Sem.Group (Loc SIMD)

/-- Synchronization scope of an atomic or fence (`thread` = 0, `threadgroup` = 1, `device` ≥ 2). -/
inductive SyncScope where | thread | threadgroup | device
  deriving DecidableEq, Repr, Inhabited, Hashable

instance : LawfulBEq SyncScope where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

def SyncScope.fromNat (sc : Nat) : SyncScope :=
  if sc == 0 then .thread else if sc == 1 then .threadgroup else .device

def hsInsertIf {α : Type} [BEq α] [Hashable α] (s : Std.HashSet α) (c : Bool) (a : α) : Std.HashSet α :=
  if c then s.insert a else s

def insertPartBy {α : Type} [BEq α] [Hashable α] (s : Std.HashSet α) (ps : Array Bool) (f : Nat → α) : Std.HashSet α :=
  (List.range ps.size).foldl (fun acc th => if ps.getD th false then acc.insert (f th) else acc) s

@[inline] def laneBit (th : Nat) : UInt32 := (1 : UInt32) <<< UInt32.ofNat (th % SIMD)
@[inline] def laneInMask (mask : UInt32) (th : Nat) : Bool := (mask &&& laneBit th) != 0

@[inline] def hmOr32 {α : Type} [BEq α] [Hashable α] (m : Std.HashMap α UInt32) (k : α) (v : UInt32) : Std.HashMap α UInt32 :=
  if v == 0 then m else m.insert k (m.getD k 0 ||| v)

def hmOr32If {α : Type} [BEq α] [Hashable α] (m : Std.HashMap α UInt32) (c : Bool) (k : α) (v : UInt32) : Std.HashMap α UInt32 :=
  if c then hmOr32 m k v else m

def SyncScope.includes : SyncScope → Nat → Nat → Nat → Nat → Bool
  | .device, _, _, _, _ => true
  | .threadgroup, g1, _, g2, _ => g1 == g2
  | .thread, _, _, _, _ => false

inductive SyncItem where
  | acc (a : Acc) (ord : IR.Ordering) (sc : SyncScope) (isRmw : Bool := false)
  | fence (tg th : Nat) (ord : IR.Ordering) (sc : SyncScope) (flags : Nat := 3)
  | bar (tg : Nat) (flags : Nat := 3) (part : Option (Array Bool) := none)
  | sgBar (tg sg : Nat) (flags : Nat := 3) (isMemBarrier : Bool := true) (laneMask : UInt32 := 0xFFFFFFFF)
  deriving Inhabited

def SyncItem.tg : SyncItem → Nat
  | .acc a _ _ _ => a.tg | .fence g _ _ _ _ => g | .bar g _ _ => g | .sgBar g _ _ _ _ => g

def SyncItem.thread? : SyncItem → Option (Nat × Nat)
  | .acc a _ _ _ => some (a.tg, a.th) | .fence g j _ _ _ => some (g, j) | .bar .. | .sgBar .. => none

def SyncItem.simdLane? : SyncItem → Option (Nat × Nat × Nat)
  | .acc a _ _ _ => some (a.tg, a.th / SIMD, a.th % SIMD)
  | .fence g j _ _ _ => some (g, j / SIMD, j % SIMD)
  | .bar .. | .sgBar .. => none

@[inline] def partAllowsTh (part : Option (Array Bool)) (th : Nat) : Bool :=
  match part with | none => true | some ps => ps.getD th false

@[inline] def partAllows (part : Option (Array Bool)) (x : SyncItem) : Bool :=
  match x.thread? with | none => true | some (_, th) => partAllowsTh part th

def atomicSyncExempt (a b : Acc) (sa sb : SyncScope) : Bool :=
  a.atomic && b.atomic && a.loc == b.loc && a.size == b.size &&
    sa.includes a.tg a.th b.tg b.th && sb.includes a.tg a.th b.tg b.th

abbrev Fp := Loc × Nat
@[inline] def inR (R : Array Bool) (j : Nat) : Bool := R.getD j false

def checkPoGo (u : Array SyncItem) (R : Array Bool) (j : Nat) (seen : Std.HashSet (Nat × Nat)) : Bool :=
  if h : j < u.size then
    match u[j].thread? with
    | none => checkPoGo u R (j + 1) seen
    | some p =>
      if seen.contains p && !inR R j then false
      else checkPoGo u R (j + 1) (if inR R j then seen.insert p else seen)
  else true
termination_by u.size - j

def checkPoB (u : Array SyncItem) (R : Array Bool) : Bool := checkPoGo u R 0 {}

structure BarState where
  seenTg : Std.HashSet Nat := {}
  seenNonTh : Std.HashSet Nat := {}
  seenTh : Std.HashSet (Nat × Nat) := {}
  barTgAll : Std.HashSet Nat := {}
  barNonTh : Std.HashSet Nat := {}
  barTh : Std.HashSet (Nat × Nat) := {}

def BarState.reached (bs : BarState) (x : SyncItem) : Bool :=
  let g := x.tg
  bs.barTgAll.contains g || match x.thread? with
    | none => bs.barNonTh.contains g | some (_, th) => bs.barTh.contains (g, th)

def BarState.recordSeen (bs : BarState) (x : SyncItem) : BarState :=
  let g := x.tg
  let seenTg := bs.seenTg.insert g
  match x.thread? with
  | none => { bs with seenTg, seenNonTh := bs.seenNonTh.insert g }
  | some (_, th) => { bs with seenTg, seenTh := bs.seenTh.insert (g, th) }

def BarState.onBar (bs : BarState) (g : Nat) (part : Option (Array Bool)) : BarState :=
  match part with
  | none => if bs.seenTg.contains g then { bs with barTgAll := bs.barTgAll.insert g } else bs
  | some ps =>
    let hit := bs.seenNonTh.contains g ||
      (List.range ps.size).any fun th => ps.getD th false && bs.seenTh.contains (g, th)
    if hit then { bs with barNonTh := bs.barNonTh.insert g, barTh := insertPartBy bs.barTh ps (g, ·) } else bs

def checkBarGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (bs : BarState) : Bool :=
  if h : j < u.size then
    let x := u[j]
    if bs.reached x && !inR R j then false else
    let bs1 := if inR R j then bs.recordSeen x else bs
    let bs2 := match x with | .bar g' fl part => if flagsCover fl sp then bs.onBar g' part else bs | _ => bs
    checkBarGo u sp R (j + 1)
      { seenTg := bs1.seenTg, seenNonTh := bs1.seenNonTh, seenTh := bs1.seenTh,
        barTgAll := bs2.barTgAll, barNonTh := bs2.barNonTh, barTh := bs2.barTh }
  else true
termination_by u.size - j

def checkBarB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool := checkBarGo u sp R 0 {}

def checkSgBarGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat)
    (seenLanes barLanes : Std.HashMap (Nat × Nat) UInt32) : Bool :=
  if h : j < u.size then
    let x := u[j]
    let fail := match x.simdLane? with
      | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j
      | none => false
    if fail then false else
    let seenLanes' := match x.simdLane? with
      | some (g, sg, l) => if inR R j then hmOr32 seenLanes (g, sg) (laneBit l) else seenLanes
      | none => seenLanes
    let barLanes' := match x with
      | .sgBar g sg fl true mask =>
        if flagsCover fl sp && ((seenLanes.getD (g, sg) 0 &&& mask) != 0) then hmOr32 barLanes (g, sg) mask else barLanes
      | _ => barLanes
    checkSgBarGo u sp R (j + 1) seenLanes' barLanes'
  else true
termination_by u.size - j

def checkSgBarB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool := checkSgBarGo u sp R 0 {} {}

structure Pub where
  dev : Std.HashSet Fp := {}
  tg : Std.HashSet (Fp × Nat) := {}
  th : Std.HashSet (Fp × Nat × Nat) := {}

def Pub.add (P : Pub) (sw : SyncScope) (gw tw : Nat) (fp : Fp) : Pub :=
  match sw with
  | .device => { dev := P.dev.insert fp, tg := P.tg.insert (fp, gw), th := P.th.insert (fp, gw, tw) }
  | .threadgroup => { P with tg := P.tg.insert (fp, gw), th := P.th.insert (fp, gw, tw) }
  | .thread => P

def Pub.hit (P : Pub) (sr : SyncScope) (gr : Nat) (fp : Fp) : Bool :=
  match sr with
  | .device => P.dev.contains fp || P.tg.contains (fp, gr)
  | .threadgroup => P.tg.contains (fp, gr)
  | .thread => false

def propRmwGo (u : Array SyncItem) (j : Nat) (P : Pub) : Pub :=
  if h : j < u.size then
    let P' := match u[j] with
      | .acc a _ sc true =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          if P.hit sc a.tg fp then P.add sc a.tg a.th fp else P
        else P
      | .acc a _ .device false =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          if P.th.contains (fp, a.tg, a.th) then P.add .device a.tg a.th fp else P
        else P
      | _ => P
    propRmwGo u (j + 1) P'
  else P
termination_by u.size - j

def propRmwPub (u : Array SyncItem) (P : Pub) : Pub :=
  propRmwGo u 0 (propRmwGo u 0 (propRmwGo u 0 (propRmwGo u 0 P)))

def Pub.covers (P : Pub) (sc : SyncScope) (gw tw : Nat) (fp : Fp) : Bool :=
  match sc with
  | .device => P.dev.contains fp && P.tg.contains (fp, gw) && P.th.contains (fp, gw, tw)
  | .threadgroup => P.tg.contains (fp, gw) && P.th.contains (fp, gw, tw)
  | .thread => true

def checkRmwClosedGo (u : Array SyncItem) (P : Pub) (j : Nat) : Bool :=
  if h : j < u.size then
    let ok := match u[j] with
      | .acc a _ sc true =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          !P.hit sc a.tg fp || P.covers sc a.tg a.th fp
        else true
      | .acc a _ .device false =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          !P.th.contains (fp, a.tg, a.th) || (P.dev.contains fp && P.tg.contains (fp, a.tg))
        else true
      | _ => true
    ok && checkRmwClosedGo u P (j + 1)
  else true
termination_by u.size - j

def checkRmwClosedB (u : Array SyncItem) (P : Pub) : Bool := checkRmwClosedGo u P 0

structure FTrack where
  th : Std.HashSet (Nat × Nat × SyncScope) := {}
  tgSeen : Std.HashSet (Nat × SyncScope) := {}
  tgBar : Std.HashSet (Nat × SyncScope) := {}
  tgBarTh : Std.HashSet (Nat × Nat × SyncScope) := {}
  sgSeen : Std.HashMap (Nat × Nat × SyncScope) UInt32 := {}
  sgBar : Std.HashMap (Nat × Nat × SyncScope) UInt32 := {}

def FTrack.addFence (ft : FTrack) (g j : Nat) (sc : SyncScope) : FTrack :=
  { ft with
    th := ft.th.insert (g, j, sc)
    tgSeen := ft.tgSeen.insert (g, sc)
    sgSeen := hmOr32 ft.sgSeen (g, j / SIMD, sc) (laneBit j) }

def ftOnPartBarSc (ft : FTrack) (g : Nat) (ps : Array Bool) (sc : SyncScope)
    (b : Std.HashSet (Nat × Nat × SyncScope)) : Std.HashSet (Nat × Nat × SyncScope) :=
  if (List.range ps.size).any fun th => ps.getD th false && ft.th.contains (g, th, sc) then
    insertPartBy b ps fun th => (g, th, sc)
  else b

def FTrack.onBar (ft : FTrack) (g : Nat) (part : Option (Array Bool)) : FTrack :=
  match part with
  | none =>
    let b := hsInsertIf ft.tgBar (ft.tgSeen.contains (g, .thread)) (g, .thread)
    let b := hsInsertIf b (ft.tgSeen.contains (g, .threadgroup)) (g, .threadgroup)
    let b := hsInsertIf b (ft.tgSeen.contains (g, .device)) (g, .device)
    { ft with tgBar := b }
  | some ps =>
    let b := ftOnPartBarSc ft g ps .thread ft.tgBarTh
    let b := ftOnPartBarSc ft g ps .threadgroup b
    let b := ftOnPartBarSc ft g ps .device b
    { ft with tgBarTh := b }

def FTrack.onSgBar (ft : FTrack) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) : FTrack :=
  if !isMemBar then ft else
  let b := hmOr32If ft.sgBar ((ft.sgSeen.getD (g, sg, .thread) 0 &&& mask) != 0) (g, sg, .thread) mask
  let b := hmOr32If b ((ft.sgSeen.getD (g, sg, .threadgroup) 0 &&& mask) != 0) (g, sg, .threadgroup) mask
  let b := hmOr32If b ((ft.sgSeen.getD (g, sg, .device) 0 &&& mask) != 0) (g, sg, .device) mask
  { ft with sgBar := b }

def FTrack.has (ft : FTrack) (g j : Nat) (sc : SyncScope) : Bool :=
  ft.th.contains (g, j, sc) || ft.tgBar.contains (g, sc) || ft.tgBarTh.contains (g, j, sc) ||
    laneInMask (ft.sgBar.getD (g, j / SIMD, sc) 0) j

def collectPubGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (ft : FTrack) (P : Pub) : Pub :=
  if h : j < u.size then
    match u[j] with
    | .fence g th o sc fl =>
      collectPubGo u sp R (j + 1) (if inR R j && isRel o && flagsCover fl sp then ft.addFence g th sc else ft) P
    | .bar g _ part => collectPubGo u sp R (j + 1) (ft.onBar g part) P
    | .sgBar g sg _ isMemBar mask => collectPubGo u sp R (j + 1) (ft.onSgBar g sg isMemBar mask) P
    | .acc a o s0 _ =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        let has (sc : SyncScope) : Bool := (inR R j && isRel o && s0 == sc) || ft.has a.tg a.th sc
        let P := if has .threadgroup then P.add .threadgroup a.tg a.th fp else P
        let P := if has .device then P.add .device a.tg a.th fp else P
        collectPubGo u sp R (j + 1) ft P
      else collectPubGo u sp R (j + 1) ft P
  else P
termination_by u.size - j

def checkAcqGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (P : Pub) (ft : FTrack) : Nat → Bool
  | 0 => true
  | j + 1 =>
    if h : j < u.size then
      match u[j] with
      | .fence g th o sc fl =>
        checkAcqGo u sp R P (if !inR R j && isAcq o && flagsCover fl sp then ft.addFence g th sc else ft) j
      | .bar g _ part => checkAcqGo u sp R P (ft.onBar g part) j
      | .sgBar g sg _ isMemBar mask => checkAcqGo u sp R P (ft.onSgBar g sg isMemBar mask) j
      | .acc b o s0 _ =>
        if b.atomic then
          let fp : Fp := (b.loc, b.size)
          let has (sr : SyncScope) : Bool := (!inR R j && isAcq o && s0 == sr) || ft.has b.tg b.th sr
          let hit (sr : SyncScope) : Bool := has sr && P.hit sr b.tg fp
          if hit .threadgroup || hit .device then false else checkAcqGo u sp R P ft j
        else checkAcqGo u sp R P ft j
    else checkAcqGo u sp R P ft j

def checkOverSwB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool :=
  let P := propRmwPub u (collectPubGo u sp R 0 {} {})
  checkRmwClosedB u P && checkAcqGo u sp R P {} u.size

def checkCutB (u : Array SyncItem) (sp : Nat) (R : Array Bool) (i k : Nat) : Bool :=
  inR R i && !inR R k && checkPoB u R && checkBarB u sp R && checkSgBarB u sp R && checkOverSwB u sp R

/-! ## Untrusted 64-bit batched multi-source propagation (`reachOverHbBatch`) -/

@[inline] private def bitOf (lane : Nat) : UInt64 := (1 : UInt64) <<< UInt64.ofNat lane
@[inline] private def hasBit (m : UInt64) (lane : Nat) : Bool := lane < 64 && (m &&& bitOf lane) != 0
@[inline] private def inBits (bits : Array UInt64) (j : Nat) : UInt64 := bits.getD j 0

@[inline] private def hmOr {α : Type} [BEq α] [Hashable α] (m : Std.HashMap α UInt64) (k : α) (v : UInt64) : Std.HashMap α UInt64 :=
  if v == 0 then m else m.insert k (m.getD k 0 ||| v)

private def allScopes : List SyncScope := [.thread, .threadgroup, .device]

/-- Union `src` across all indices `i < n` satisfying `pred i` (seeding with `seed`), then
if non-zero OR that union into `dst` at every matching `key i`; returns `(dst', uMask)`. -/
private def broadcastOr {α : Type} [BEq α] [Hashable α] (n : Nat) (pred : Nat → Bool)
    (key : Nat → α) (src dst : Std.HashMap α UInt64) (seed : UInt64 := 0) :
    Std.HashMap α UInt64 × UInt64 := Id.run do
  let mut uMask := seed
  for i in [0:n] do
    if pred i then uMask := uMask ||| src.getD (key i) 0
  if uMask == 0 then return (dst, 0)
  let mut out := dst
  for i in [0:n] do
    if pred i then out := hmOr out (key i) uMask
  return (out, uMask)

private structure FTrackMask where
  th : Std.HashMap (Nat × Nat × SyncScope) UInt64 := {}
  tgSeen : Std.HashMap (Nat × SyncScope) UInt64 := {}
  tgBar : Std.HashMap (Nat × SyncScope) UInt64 := {}
  tgBarTh : Std.HashMap (Nat × Nat × SyncScope) UInt64 := {}
  sgSeen : Std.HashMap (Nat × Nat × Nat × SyncScope) UInt64 := {}
  sgBar : Std.HashMap (Nat × Nat × Nat × SyncScope) UInt64 := {}

def FTrackMask.addFence (ft : FTrackMask) (g j : Nat) (sc : SyncScope) (m : UInt64) : FTrackMask :=
  if m == 0 then ft else
  { ft with th := hmOr ft.th (g, j, sc) m, tgSeen := hmOr ft.tgSeen (g, sc) m,
            sgSeen := hmOr ft.sgSeen (g, j / SIMD, j % SIMD, sc) m }

def FTrackMask.onBar (ft : FTrackMask) (g : Nat) (part : Option (Array Bool)) : FTrackMask :=
  match part with
  | none => { ft with tgBar := allScopes.foldl (fun b sc => hmOr b (g, sc) (ft.tgSeen.getD (g, sc) 0)) ft.tgBar }
  | some ps =>
    { ft with tgBarTh := allScopes.foldl (fun b sc =>
        (broadcastOr ps.size (ps.getD · false) (fun th => (g, th, sc)) ft.th b).1) ft.tgBarTh }

def FTrackMask.onSgBar (ft : FTrackMask) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) : FTrackMask :=
  if !isMemBar || mask == 0 then ft else
  { ft with sgBar := allScopes.foldl (fun b sc =>
      (broadcastOr SIMD (laneInMask mask) (fun l => (g, sg, l, sc)) ft.sgSeen b).1) ft.sgBar }

def FTrackMask.mask (ft : FTrackMask) (g j : Nat) (sc : SyncScope) : UInt64 :=
  ft.th.getD (g, j, sc) 0 ||| ft.tgBar.getD (g, sc) 0 |||
    ft.tgBarTh.getD (g, j, sc) 0 ||| ft.sgBar.getD (g, j / SIMD, j % SIMD, sc) 0

private structure PubMask where
  dev : Std.HashMap Fp UInt64 := {}
  tg : Std.HashMap (Fp × Nat) UInt64 := {}
  th : Std.HashMap (Fp × Nat × Nat) UInt64 := {}

def PubMask.add (P : PubMask) (sw : SyncScope) (gw tw : Nat) (fp : Fp) (m : UInt64) : PubMask :=
  if m == 0 then P else match sw with
  | .device => { dev := hmOr P.dev fp m, tg := hmOr P.tg (fp, gw) m, th := hmOr P.th (fp, gw, tw) m }
  | .threadgroup => { P with tg := hmOr P.tg (fp, gw) m, th := hmOr P.th (fp, gw, tw) m }
  | .thread => P

def PubMask.hit (P : PubMask) (sr : SyncScope) (gr : Nat) (fp : Fp) : UInt64 :=
  match sr with
  | .device => P.dev.getD fp 0 ||| P.tg.getD (fp, gr) 0
  | .threadgroup => P.tg.getD (fp, gr) 0
  | .thread => 0

private def propRmwPubMaskOnce (u : Array SyncItem) (P0 : PubMask) : PubMask := Id.run do
  let mut P := P0
  for x in u do
    match x with
    | .acc a _ sc true =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        P := P.add sc a.tg a.th fp (P.hit sc a.tg fp)
    | .acc a _ .device false =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        P := P.add .device a.tg a.th fp (P.th.getD (fp, a.tg, a.th) 0)
    | _ => pure ()
  return P

private def propStepBatch (u : Array SyncItem) (sp : Nat) (bits : Array UInt64) : Array UInt64 × Bool := Id.run do
  let n := u.size
  let mut bits := bits
  let mut changed := false
  let orBit (bits : Array UInt64) (changed : Bool) (j : Nat) (hm : UInt64) : Array UInt64 × Bool :=
    let cur := inBits bits j; let nxt := cur ||| hm
    if nxt != cur then (bits.setIfInBounds j nxt, true) else (bits, changed)
  let mut seenTh : Std.HashMap (Nat × Nat) UInt64 := {}
  let mut seenTg : Std.HashMap Nat UInt64 := {}
  let mut seenNonTh : Std.HashMap Nat UInt64 := {}
  let mut barTgAll : Std.HashMap Nat UInt64 := {}
  let mut barNonTh : Std.HashMap Nat UInt64 := {}
  let mut barTh : Std.HashMap (Nat × Nat) UInt64 := {}
  let mut seenSg : Std.HashMap (Nat × Nat × Nat) UInt64 := {}
  let mut barSg : Std.HashMap (Nat × Nat × Nat) UInt64 := {}
  let mut ft : FTrackMask := {}
  let mut P : PubMask := {}
  for h : j in [0:n] do
    let x := u[j]
    let hitPo := match x.thread? with | some p => seenTh.getD p 0 | none => 0
    let hitBar := barTgAll.getD x.tg 0 ||| match x.thread? with
      | none => barNonTh.getD x.tg 0 | some (_, th) => barTh.getD (x.tg, th) 0
    let hitSg := match x.simdLane? with | some p => barSg.getD p 0 | none => 0
    let (b', c') := orBit bits changed j (hitPo ||| hitBar ||| hitSg)
    bits := b'; changed := c'
    let rj := inBits bits j
    if rj != 0 then
      match x.thread? with
      | some p => seenTh := hmOr seenTh p rj
      | none => seenNonTh := hmOr seenNonTh x.tg rj
      seenTg := hmOr seenTg x.tg rj
      if let some p := x.simdLane? then seenSg := hmOr seenSg p rj
    match x with
    | .bar g fl part =>
      if flagsCover fl sp then
        match part with
        | none => barTgAll := hmOr barTgAll g (seenTg.getD g 0)
        | some ps =>
          let (bt, uMask) := broadcastOr ps.size (ps.getD · false) (g, ·) seenTh barTh (seenNonTh.getD g 0)
          barTh := bt; barNonTh := hmOr barNonTh g uMask
      ft := ft.onBar g part
    | .sgBar g sg fl imb mask =>
      if imb && flagsCover fl sp && mask != 0 then
        barSg := (broadcastOr SIMD (laneInMask mask) (fun l => (g, sg, l)) seenSg barSg).1
      ft := ft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if isRel o && flagsCover fl sp && rj != 0 then ft := ft.addFence g th sc rj
    | .acc a o s0 _ =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        for sc in [SyncScope.threadgroup, .device] do
          P := P.add sc a.tg a.th fp ((if isRel o && s0 == sc then rj else 0) ||| ft.mask a.tg a.th sc)
  P := propRmwPubMaskOnce u (propRmwPubMaskOnce u (propRmwPubMaskOnce u (propRmwPubMaskOnce u P)))
  let mut aft : FTrackMask := {}
  for h : j in [0:n] do
    match u[j] with
    | .bar g _ part => aft := aft.onBar g part
    | .sgBar g sg _ imb mask => aft := aft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if isAcq o && flagsCover fl sp then
        let (b', c') := orBit bits changed j (aft.mask g th sc)
        bits := b'; changed := c'
    | .acc b o s0 _ =>
      if b.atomic then
        let fp : Fp := (b.loc, b.size)
        for sr in [SyncScope.threadgroup, .device] do
          let hm := P.hit sr b.tg fp
          if hm != 0 then
            if isAcq o && s0 == sr then
              let (b', c') := orBit bits changed j hm
              bits := b'; changed := c'
            aft := aft.addFence b.tg b.th sr hm
  return (bits, changed)

private def reachBatchLoop (u : Array SyncItem) (sp : Nat) : Nat → Array UInt64 → Array UInt64
  | 0, bits => bits
  | fuel + 1, bits =>
    let (bits', changed) := propStepBatch u sp bits
    if changed then reachBatchLoop u sp fuel bits' else bits'

def reachOverHbBatch (u : Array SyncItem) (srcs : Array Nat) (maxIter : Nat := 64) (sp : Nat := 1) : Array UInt64 :=
  let limit := min srcs.size 64
  let bits0 := Id.run do
    let mut b := Array.replicate u.size (0 : UInt64)
    for l in [0:limit] do
      if h : l < srcs.size then
        let src := srcs[l]; b := b.setIfInBounds src (inBits b src ||| bitOf l)
    return b
  reachBatchLoop u sp maxIter bits0

def extractBatchCut (bits : Array UInt64) (lane : Nat) : Array Bool :=
  if lane < 64 then let mask := bitOf lane; bits.map fun m => (m &&& mask) != 0
  else Array.replicate bits.size false

/-! ## Race predicate, write-write check, and verified judge -/

def conflictBase (a b : Acc) (sa sb : SyncScope) (i k : Nat) (x : Loc) : Bool :=
  decide (i < k) && a.covers x && b.covers x && (a.write || b.write) && !atomicSyncExempt a b sa sb

def racySyncB (u : Array SyncItem) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ sa _), some (.acc b _ sb _) =>
    conflictBase a b sa sb i k x &&
      ((a.tg != b.tg && x.space == 1) || (a.tg == b.tg && a.th / SIMD != b.th / SIMD))
  | _, _ => false

def sameSimdAtomicConflict (u : Array SyncItem) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ sa _), some (.acc b _ sb _) =>
    conflictBase a b sa sb i k x && (a.atomic || b.atomic) &&
      a.tg == b.tg && a.th != b.th && a.th / SIMD == b.th / SIMD
  | _, _ => false

def lastSyncB (u : Array SyncItem) (a : Acc) (x : Loc) (interval whole : Bool) (j : Nat) : Bool :=
  if h : j < u.size then
    match u[j] with
    | .bar g fl part =>
      if interval && g == a.tg && flagsCover fl x.space && partAllowsTh part a.th then true
      else lastSyncB u a x interval whole (j + 1)
    | .acc b _ _ _ =>
      if b.tg == a.tg && b.th == a.th && b.write && b.covers x then false
      else lastSyncB u a x interval whole (j + 1)
    | .fence .. | .sgBar .. => lastSyncB u a x interval whole (j + 1)
  else whole
termination_by u.size - j

def wwSyncOK (u : Array SyncItem) (whole : Bool) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ _ _), some (.acc b _ _ _) =>
    if a.write && b.write && !a.atomic && !b.atomic then
      let iv := a.tg == b.tg
      lastSyncB u a x iv whole (i + 1) && lastSyncB u b x iv whole (k + 1) &&
        (match a.byteAt x, b.byteAt x with | some b1, some b2 => b1 != b2 | _, _ => false) &&
        u.all fun | .acc c _ _ _ => decide (c.loc.space < 4) | _ => true
    else true
  | _, _ => false

def atClaimSync (u : Array SyncItem) (c : Claim) (i : Nat) : Bool :=
  match u[i]? with | some (.acc a _ _ _) => c.at a | _ => false

def checkPairSyncB (u : Array SyncItem) (whole : Bool) (c : Claim) (p : Pair) (R1 R2 : Array Bool) : Bool :=
  racySyncB u p.i p.k p.x && wwSyncOK u whole p.i p.k p.x &&
    (p.mine == p.i || p.mine == p.k) && atClaimSync u c p.mine &&
    checkCutB u p.x.space R1 p.i p.k && checkCutB u p.x.space R2 p.k p.i

def searchSync (u : Array SyncItem) (c : Claim) (cap : Nat := 64) : Option (Array Pair × Bool) := Id.run do
  let mut mine : Std.HashMap Loc (Array Nat) := {}
  for h : i in [0:u.size] do
    if let .acc a _ _ _ := u[i] then
      if c.at a then
        for d in [0:min a.size 4096] do
          let x := a.loc.add d; mine := mine.insert x ((mine.getD x #[]).push i)
  if mine.isEmpty then return none
  let mut pref : Array Pair := #[]
  let mut rest : Array Pair := #[]
  let mut any := false
  for h : k in [0:u.size] do
    if pref.size ≥ cap then break
    if let .acc b _ sb _ := u[k] then
      if b.loc.space ≥ 4 then continue
      for d in [0:min b.size 4096] do
        let x := b.loc.add d
        for i in mine.getD x #[] do
          if i == k then continue
          let some (.acc a _ sa _) := u[i]? | continue
          let cross := a.tg != b.tg && x.space == 1
          let inside := a.tg == b.tg && a.th != b.th
          let conflict := (a.write || b.write) && !atomicSyncExempt a b sa sb
          if conflict && (cross || inside) then any := true
          if conflict && (cross || (inside && a.th / SIMD != b.th / SIMD)) then
            let p : Pair := if i < k then ⟨i, k, x, i⟩ else ⟨k, i, x, i⟩
            if c.other == some (b.th, b.tg, b.line) then pref := pref.push p
            else if rest.size < cap then rest := rest.push p
  return some (pref ++ rest, any)

inductive SyncOutcome where
  | confirmed (p : Pair)
  | noAccess (why : String)
  | ordered (why : String)
  | benign (why : String)
  | none (why : String)

def checkBatchChunk (u : Array SyncItem) (whole : Bool) (c : Claim) (cands : Array Pair)
    (sp0 : Nat) (bits : Array UInt64) (idx endIdx m : Nat) :
    Option (Pair × Array Bool × Array Bool) :=
  let pos := idx + m
  if h : pos < endIdx ∧ pos < cands.size then
    let p := cands[pos]
    let (l1, l2) := (2 * m, 2 * m + 1)
    let found : Option (Pair × Array Bool × Array Bool) :=
      if p.x.space == sp0 && (hasBit (inBits bits p.k) l1 || hasBit (inBits bits p.i) l2) then none
      else
        let (R1, R2) := (extractBatchCut bits l1, extractBatchCut bits l2)
        if p.x.space == sp0 && checkPairSyncB u whole c p R1 R2 then some (p, R1, R2)
        else if racySyncB u p.i p.k p.x && wwSyncOK u whole p.i p.k p.x &&
            (p.mine == p.i || p.mine == p.k) && atClaimSync u c p.mine then
          let bits' := reachOverHbBatch u #[p.i, p.k] 64 p.x.space
          if !hasBit (inBits bits' p.k) 0 && !hasBit (inBits bits' p.i) 1 then
            let (R1', R2') := (extractBatchCut bits' 0, extractBatchCut bits' 1)
            if checkPairSyncB u whole c p R1' R2' then some (p, R1', R2') else none
          else none
        else none
    found.orElse fun _ => checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
  else none
termination_by endIdx - (idx + m)

def findVerified (u : Array SyncItem) (whole : Bool) (c : Claim) (cands : Array Pair) (idx : Nat) :
    Option (Pair × Array Bool × Array Bool) :=
  if h : idx < cands.size then
    let endIdx := min cands.size (idx + 32)
    let sp0 := cands[idx].x.space
    let srcs := Id.run do
      let mut s : Array Nat := Array.mkEmpty ((endIdx - idx) * 2)
      for pos in [idx:endIdx] do
        if hp : pos < cands.size then s := (s.push cands[pos].i).push cands[pos].k
      return s
    let bits := reachOverHbBatch u srcs 64 sp0
    (checkBatchChunk u whole c cands sp0 bits idx endIdx 0).orElse fun _ =>
      findVerified u whole c cands endIdx
  else none
termination_by cands.size - idx
decreasing_by
  have : idx < min cands.size (idx + 32) := by omega
  omega

def judgeSync (u : Array SyncItem) (whole : Bool) (c : Claim) : SyncOutcome :=
  match searchSync u c with
  | none => .noAccess s!"the witness makes no access at line {c.line} in the claimed allocation"
  | some (cands, any) =>
    match findVerified u whole c cands 0 with
    | some (p, R1, R2) =>
      if checkPairSyncB u whole c p R1 R2 then .confirmed p else .none "unreachable"
    | none =>
      if !cands.isEmpty then
        .ordered s!"the conflicting accesses at line {c.line} are ordered by barriers, fences or atomics that are not relaxed (or are benign write/write overlaps)"
      else if any then .benign "the conflicting accesses are of one SIMD group"
      else .none s!"no access of another thread conflicts with the access at line {c.line}"

end AIRLean.Check.SyncRace
