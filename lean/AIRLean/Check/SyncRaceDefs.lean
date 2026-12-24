import AIRLean.Check.Race
import AIRLean.Check.RelaxedDefs
import Std.Data.HashSet

namespace AIRLean.Check.SyncRace
open AIRLean.Check.Race (Acc Pair Claim flagsCover)
open AIRLean.Check.Relaxed (isRel isAcq)
open AIRLean.Sem.Group (Loc SIMD)

/-- Synchronization scope of an atomic or fence:
- `thread` (`scope = 0`): `thread_scope_thread` (same thread only),
- `threadgroup` (`scope = 1`): `thread_scope_threadgroup` (same threadgroup only),
- `device` (`scope ≥ 2`): `thread_scope_device` / system / LLVM / unknown. -/
inductive SyncScope where
  | thread
  | threadgroup
  | device
  deriving DecidableEq, Repr, Inhabited, Hashable


instance : LawfulBEq SyncScope where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl


def SyncScope.fromNat (sc : Nat) : SyncScope :=
  if sc == 0 then .thread else if sc == 1 then .threadgroup else .device


def hsInsertIf {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (c : Bool) (a : α) : Std.HashSet α :=
  if c then s.insert a else s


/-- Insert `f th` into `s` for every thread index `th` with `ps.getD th false = true`. -/
def insertPartBy {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (ps : Array Bool) (f : Nat → α) : Std.HashSet α :=
  (List.range ps.size).foldl (fun acc th => if ps.getD th false then acc.insert (f th) else acc) s


/-- 32-bit lane mask bit for thread index `th` (`th % SIMD`). -/
@[inline] def laneBit (th : Nat) : UInt32 :=
  (1 : UInt32) <<< UInt32.ofNat (th % SIMD)


/-- Does lane `th % SIMD` participate in `mask`? -/
@[inline] def laneInMask (mask : UInt32) (th : Nat) : Bool :=
  (mask &&& laneBit th) != 0


@[inline] def hmOr32 {α : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α UInt32) (k : α) (v : UInt32) : Std.HashMap α UInt32 :=
  if v == 0 then m else m.insert k (m.getD k 0 ||| v)


def hmOr32If {α : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α UInt32) (c : Bool) (k : α) (v : UInt32) : Std.HashMap α UInt32 :=
  if c then hmOr32 m k v else m


/-- Does scope `s` include cross-thread synchronization between `(g1, t1)` and `(g2, t2)`?
`thread` (`thread_scope_thread`, scope 0) orders only within a single thread, which is already
captured by program order `Po` — it never establishes a cross-thread synchronizes-with edge. -/
def SyncScope.includes : SyncScope → Nat → Nat → Nat → Nat → Bool
  | .device, _, _, _, _ => true
  | .threadgroup, g1, _, g2, _ => g1 == g2
  | .thread, _, _, _, _ => false


/-- An item of a sync-annotated trace. -/
inductive SyncItem where
  | acc (a : Acc) (ord : IR.Ordering) (sc : SyncScope) (isRmw : Bool := false)
  | fence (tg th : Nat) (ord : IR.Ordering) (sc : SyncScope) (flags : Nat := 3)
  | bar (tg : Nat) (flags : Nat := 3) (part : Option (Array Bool) := none)
  | sgBar (tg sg : Nat) (flags : Nat := 3) (isMemBarrier : Bool := true)
      (laneMask : UInt32 := 0xFFFFFFFF)
  deriving Inhabited


def SyncItem.tg : SyncItem → Nat
  | .acc a _ _ _ => a.tg
  | .fence g _ _ _ _ => g
  | .bar g _ _ => g
  | .sgBar g _ _ _ _ => g


def SyncItem.thread? : SyncItem → Option (Nat × Nat)
  | .acc a _ _ _ => some (a.tg, a.th)
  | .fence g j _ _ _ => some (g, j)
  | .bar _ _ _ | .sgBar .. => none


def SyncItem.simdLane? : SyncItem → Option (Nat × Nat × Nat)
  | .acc a _ _ _ => some (a.tg, a.th / SIMD, a.th % SIMD)
  | .fence g j _ _ _ => some (g, j / SIMD, j % SIMD)
  | .bar _ _ _ | .sgBar .. => none


/-- Does thread `th` participate in a barrier with optional participating-thread bitmap `part`?
`none` means all threads in the threadgroup waited; `some ps` requires `ps.getD th false = true`. -/
@[inline] def partAllowsTh (part : Option (Array Bool)) (th : Nat) : Bool :=
  match part with
  | none => true
  | some ps => ps.getD th false


/-- Does item `x` participate in a barrier with optional participating-thread bitmap `part`?
Thread items (`.acc`, `.fence`) must have their thread bit set; non-thread barrier items
participate unconditionally. -/
@[inline] def partAllows (part : Option (Array Bool)) (x : SyncItem) : Bool :=
  match x.thread? with
  | none => true
  | some (_, th) => partAllowsTh part th


/-- Exact atomic-vs-atomic race exemption for a cross-thread pair of accesses:
both are atomic, they touch the exact same base location and byte width (no mixed-size / torn
atomic overlap), and each operation's synchronization scope mutually includes the other thread. -/
def atomicSyncExempt (a b : Acc) (sa sb : SyncScope) : Bool :=
  a.atomic && b.atomic && a.loc == b.loc && a.size == b.size &&
    sa.includes a.tg a.th b.tg b.th && sb.includes a.tg a.th b.tg b.th



/-- Canonical synchronization footprint of an atomic operation: exact `(loc, size)` in canonical
`MTLBuffer` coordinates (matching `atomicSyncExempt`, while allowing aliased views of the same
`MTLBuffer` with distinct `via` to synchronize — zero false positives). -/
abbrev Fp := Loc × Nat


/-- Membership in candidate cut set `R`. -/
@[inline] def inR (R : Array Bool) (j : Nat) : Bool := R.getD j false


def checkPoGo (u : Array SyncItem) (R : Array Bool) (j : Nat)
    (seen : Std.HashSet (Nat × Nat)) : Bool :=
  if h : j < u.size then
    match u[j].thread? with
    | none => checkPoGo u R (j + 1) seen
    | some p =>
      if seen.contains p && !inR R j then false
      else
        let seen' := if inR R j then seen.insert p else seen
        checkPoGo u R (j + 1) seen'
  else true
termination_by u.size - j


def checkPoB (u : Array SyncItem) (R : Array Bool) : Bool :=
  checkPoGo u R 0 {}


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
    | none => bs.barNonTh.contains g
    | some (_, th) => bs.barTh.contains (g, th)


def BarState.recordSeen (bs : BarState) (x : SyncItem) : BarState :=
  let g := x.tg
  let seenTg := bs.seenTg.insert g
  match x.thread? with
  | none => { bs with seenTg, seenNonTh := bs.seenNonTh.insert g }
  | some (_, th) => { bs with seenTg, seenTh := bs.seenTh.insert (g, th) }


def BarState.onBar (bs : BarState) (g : Nat) (part : Option (Array Bool)) : BarState :=
  match part with
  | none =>
    if bs.seenTg.contains g then { bs with barTgAll := bs.barTgAll.insert g } else bs
  | some ps =>
    let hit := bs.seenNonTh.contains g ||
      (List.range ps.size).any fun th => ps.getD th false && bs.seenTh.contains (g, th)
    if hit then
      { bs with
        barNonTh := bs.barNonTh.insert g
        barTh := insertPartBy bs.barTh ps fun th => (g, th) }
    else bs


def checkBarGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (bs : BarState) : Bool :=
  if h : j < u.size then
    let x := u[j]
    if bs.reached x && !inR R j then false
    else
      let bs1 := if inR R j then bs.recordSeen x else bs
      let bs2 := match x with
        | .bar g' fl part => if flagsCover fl sp then bs.onBar g' part else bs
        | _ => bs
      let bs' : BarState := {
        seenTg := bs1.seenTg
        seenNonTh := bs1.seenNonTh
        seenTh := bs1.seenTh
        barTgAll := bs2.barTgAll
        barNonTh := bs2.barNonTh
        barTh := bs2.barTh
      }
      checkBarGo u sp R (j + 1) bs'
  else true
termination_by u.size - j


def checkBarB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool :=
  checkBarGo u sp R 0 {}


structure BarInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat)
    (bs : BarState) : Prop where
  seenTg : ∀ a x, a < j → inR R a = true → u[a]? = some x → bs.seenTg.contains x.tg = true
  seenNonTh : ∀ a x, a < j → inR R a = true → u[a]? = some x → x.thread? = none →
    bs.seenNonTh.contains x.tg = true
  seenTh : ∀ a x g th, a < j → inR R a = true → u[a]? = some x → x.thread? = some (g, th) →
    bs.seenTh.contains (x.tg, th) = true
  bar : ∀ a c x fl part y, a < c → c < j → inR R a = true → u[a]? = some x →
    u[c]? = some (.bar x.tg fl part) → flagsCover fl sp = true →
    partAllows part x = true → x.tg = y.tg → partAllows part y = true →
    bs.reached y = true


def checkSgBarGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat)
    (seenLanes barLanes : Std.HashMap (Nat × Nat) UInt32) : Bool :=
  if h : j < u.size then
    let x := u[j]
    let fail := match x.simdLane? with
      | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j
      | none => false
    if fail then false
    else
      let seenLanes' := match x.simdLane? with
        | some (g, sg, l) => if inR R j then hmOr32 seenLanes (g, sg) (laneBit l) else seenLanes
        | none => seenLanes
      let barLanes' := match x with
        | .sgBar g sg fl true mask =>
          if flagsCover fl sp && ((seenLanes.getD (g, sg) 0 &&& mask) != 0) then
            hmOr32 barLanes (g, sg) mask
          else barLanes
        | _ => barLanes
      checkSgBarGo u sp R (j + 1) seenLanes' barLanes'
  else true
termination_by u.size - j


def checkSgBarB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool :=
  checkSgBarGo u sp R 0 {} {}


/-- Published atomic releases reachable from `R`, keyed by exact canonical footprint `Fp = (loc, size)`:
- `dev`: device-scope published footprints
- `tg`: threadgroup-level published `(fp, gw)` pairs
- `th`: per-thread published `(fp, gw, tw)` triples (for exact same-thread `po-loc` release sequences). -/
structure Pub where
  dev : Std.HashSet Fp := {}
  tg : Std.HashSet (Fp × Nat) := {}
  th : Std.HashSet (Fp × Nat × Nat) := {}


/-- Publish exact footprint `fp` written by thread `(gw, tw)` at scope `sw`. -/
def Pub.add (P : Pub) (sw : SyncScope) (gw tw : Nat) (fp : Fp) : Pub :=
  match sw with
  | .device => { dev := P.dev.insert fp, tg := P.tg.insert (fp, gw), th := P.th.insert (fp, gw, tw) }
  | .threadgroup => { P with tg := P.tg.insert (fp, gw), th := P.th.insert (fp, gw, tw) }
  | .thread => P


/-- Does `P` contain a published release on footprint `fp` whose scope and `sr` mutually include
the writer and reader threadgroups? -/
def Pub.hit (P : Pub) (sr : SyncScope) (gr : Nat) (fp : Fp) : Bool :=
  match sr with
  | .device => P.dev.contains fp || P.tg.contains (fp, gr)
  | .threadgroup => P.tg.contains (fp, gr)
  | .thread => false


/-- One linear pass over `u` propagating both cross-thread atomic RMW release sequences and
same-thread `po-loc` atomic-write scope upgrades into `P`. -/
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


/-- Four linear RMW + `po-loc` passes over `u` reach the exact fixed point for arbitrary chains
of TG releases, TG RMWs, same-thread `po-loc` `.device` upgrades, and cross-TG `.device` RMWs.
Certified by `checkRmwClosedB`. -/
def propRmwPub (u : Array SyncItem) (P : Pub) : Pub :=
  propRmwGo u 0 (propRmwGo u 0 (propRmwGo u 0 (propRmwGo u 0 P)))


/-- Certified linear scan verifying `P` is closed under both cross-thread atomic RMW steps and
same-thread `po-loc` atomic-write release-sequence steps. -/
def checkRmwClosedGo (u : Array SyncItem) (P : Pub) (j : Nat) : Bool :=
  if h : j < u.size then
    let ok := match u[j] with
      | .acc a _ .device true =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          !P.hit .device a.tg fp ||
            (P.dev.contains fp && P.tg.contains (fp, a.tg) && P.th.contains (fp, a.tg, a.th))
        else true
      | .acc a _ .threadgroup true =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          !P.hit .threadgroup a.tg fp ||
            (P.tg.contains (fp, a.tg) && P.th.contains (fp, a.tg, a.th))
        else true
      | .acc a _ .device false =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          !P.th.contains (fp, a.tg, a.th) ||
            (P.dev.contains fp && P.tg.contains (fp, a.tg))
        else true
      | _ => true
    ok && checkRmwClosedGo u P (j + 1)
  else true
termination_by u.size - j


def checkRmwClosedB (u : Array SyncItem) (P : Pub) : Bool :=
  checkRmwClosedGo u P 0


/-- Fence-tracking sets (reused symmetrically for forward release collection and backward
acquire checking), with participating-thread sets for `.bar` and 32-bit lane masks for `.sgBar`. -/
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


/-- Forward pass: collect all atomic writes directly released by some `p ∈ R` for space `sp`
into `Pub` (keyed by exact canonical footprint `Fp = (loc, size)`). -/
def collectPubGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (ft : FTrack)
    (P : Pub) : Pub :=
  if h : j < u.size then
    match u[j] with
    | .fence g th o sc fl =>
      let ft' := if inR R j && isRel o && flagsCover fl sp then ft.addFence g th sc else ft
      collectPubGo u sp R (j + 1) ft' P
    | .bar g _ part => collectPubGo u sp R (j + 1) (ft.onBar g part) P
    | .sgBar g sg _ isMemBar mask =>
      collectPubGo u sp R (j + 1) (ft.onSgBar g sg isMemBar mask) P
    | .acc a o s0 _ =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        let has (sc : SyncScope) : Bool :=
          (inR R j && isRel o && s0 == sc) || ft.has a.tg a.th sc
        let P := if has .threadgroup then P.add .threadgroup a.tg a.th fp else P
        let P := if has .device then P.add .device a.tg a.th fp else P
        collectPubGo u sp R (j + 1) ft P
      else collectPubGo u sp R (j + 1) ft P
  else P
termination_by u.size - j


/-- Backward pass: verify no atomic read `r` acquired by some `q ∉ R` for space `sp` hits `P`. -/
def checkAcqGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (P : Pub) (ft : FTrack) : Nat → Bool
  | 0 => true
  | j + 1 =>
    if h : j < u.size then
      match u[j] with
      | .fence g th o sc fl =>
        let ft' := if !inR R j && isAcq o && flagsCover fl sp then ft.addFence g th sc else ft
        checkAcqGo u sp R P ft' j
      | .bar g _ part => checkAcqGo u sp R P (ft.onBar g part) j
      | .sgBar g sg _ isMemBar mask =>
        checkAcqGo u sp R P (ft.onSgBar g sg isMemBar mask) j
      | .acc b o s0 _ =>
        if b.atomic then
          let fp : Fp := (b.loc, b.size)
          let has (sr : SyncScope) : Bool :=
            (!inR R j && isAcq o && s0 == sr) || ft.has b.tg b.th sr
          let hit (sr : SyncScope) : Bool := has sr && P.hit sr b.tg fp
          if hit .threadgroup || hit .device then false
          else checkAcqGo u sp R P ft j
        else checkAcqGo u sp R P ft j
    else checkAcqGo u sp R P ft j


def checkOverSwB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool :=
  let P0 := collectPubGo u sp R 0 {} {}
  let P := propRmwPub u P0
  checkRmwClosedB u P && checkAcqGo u sp R P {} u.size


/-- Certified check that `R` separates `i` from `k` in `OverHb u sp`:
`i ∈ R`, `k ∉ R`, and `R` is closed under `Po`, `BarOrd sp`, `SgBarOrd sp`, and `OverSw sp`. -/
def checkCutB (u : Array SyncItem) (sp : Nat) (R : Array Bool) (i k : Nat) : Bool :=
  inR R i && !inR R k && checkPoB u R && checkBarB u sp R && checkSgBarB u sp R &&
    checkOverSwB u sp R


/-- One forward propagation pass of `OverHb u sp` on `R`:
1. Propagate `Po`, `BarOrd sp`, `SgBarOrd sp` and collect published releases `P`.
2. Close `P` under atomic RMW and same-thread `po-loc` release sequences (`propRmwPub`).
3. Propagate `OverSw sp` from `P` to acquired atomic reads and acquire fences (`ExecIntraOrd`). -/
private def propStep (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Array Bool × Bool := Id.run do
  let n := u.size
  let mut R := R
  let mut changed := false
  let mut seenTh : Std.HashSet (Nat × Nat) := {}
  let mut bs : BarState := {}
  let mut seenSg : Std.HashMap (Nat × Nat) UInt32 := {}
  let mut barSg : Std.HashMap (Nat × Nat) UInt32 := {}
  let mut ft : FTrack := {}
  let mut P : Pub := {}
  -- Pass 1: propagate IntraOrd and collect directly published releases
  for h : j in [0:n] do
    let x := u[j]
    let mut rj := inR R j
    if !rj then
      let hitPo := match x.thread? with | some p => seenTh.contains p | none => false
      let hitBar := bs.reached x
      let hitSg := match x.simdLane? with
        | some (g, sg, l) => laneInMask (barSg.getD (g, sg) 0) l
        | none => false
      if hitPo || hitBar || hitSg then
        rj := true
        R := R.setIfInBounds j true
        changed := true
    if rj then
      if let some p := x.thread? then seenTh := seenTh.insert p
      bs := bs.recordSeen x
      if let some (g, sg, l) := x.simdLane? then seenSg := hmOr32 seenSg (g, sg) (laneBit l)
    match x with
    | .bar g fl part =>
      if flagsCover fl sp then bs := bs.onBar g part
      ft := ft.onBar g part
    | .sgBar g sg fl imb mask =>
      if imb && flagsCover fl sp && ((seenSg.getD (g, sg) 0 &&& mask) != 0) then
        barSg := hmOr32 barSg (g, sg) mask
      ft := ft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if rj && isRel o && flagsCover fl sp then ft := ft.addFence g th sc
    | .acc a o s0 _ =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        for sc in [SyncScope.threadgroup, .device] do
          if (rj && isRel o && s0 == sc) || ft.has a.tg a.th sc then
            P := P.add sc a.tg a.th fp
  -- Close P under atomic RMW and same-thread po-loc release sequences
  P := propRmwPub u P
  -- Pass 2: propagate OverSw from P to acquired atomic reads and subsequent acquire fences
  let mut aft : FTrack := {}
  for h : j in [0:n] do
    match u[j] with
    | .bar g _ part => aft := aft.onBar g part
    | .sgBar g sg _ imb mask => aft := aft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if isAcq o && flagsCover fl sp && !inR R j && aft.has g th sc then
        R := R.setIfInBounds j true
        changed := true
    | .acc b o s0 _ =>
      if b.atomic then
        let fp : Fp := (b.loc, b.size)
        for sr in [SyncScope.threadgroup, .device] do
          if P.hit sr b.tg fp then
            if isAcq o && s0 == sr && !inR R j then
              R := R.setIfInBounds j true
              changed := true
            aft := aft.addFence b.tg b.th sr
  return (R, changed)


private def reachLoop (u : Array SyncItem) (sp : Nat) : Nat → Array Bool → Array Bool
  | 0, R => R
  | fuel + 1, R =>
    let (R', changed) := propStep u sp R
    if changed then reachLoop u sp fuel R' else R'


/-- Compute the forward closure of `{src}` under `OverHb u sp` (untrusted; verified by `checkCutB`). -/
def reachOverHb (u : Array SyncItem) (src : Nat) (maxIter : Nat := 64) (sp : Nat := 1) :
    Array Bool :=
  let R0 := (Array.replicate u.size false).setIfInBounds src true
  reachLoop u sp maxIter R0


@[inline] private def bitOf (lane : Nat) : UInt64 :=
  (1 : UInt64) <<< UInt64.ofNat lane


@[inline] private def hasBit (m : UInt64) (lane : Nat) : Bool :=
  lane < 64 && (m &&& bitOf lane) != 0


@[inline] private def inBits (bits : Array UInt64) (j : Nat) : UInt64 :=
  bits.getD j 0


@[inline] private def hmOr {α : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α UInt64) (k : α) (v : UInt64) : Std.HashMap α UInt64 :=
  if v == 0 then m else m.insert k (m.getD k 0 ||| v)


private structure FTrackMask where
  th : Std.HashMap (Nat × Nat × SyncScope) UInt64 := {}
  tgSeen : Std.HashMap (Nat × SyncScope) UInt64 := {}
  tgBar : Std.HashMap (Nat × SyncScope) UInt64 := {}
  tgBarTh : Std.HashMap (Nat × Nat × SyncScope) UInt64 := {}
  sgSeen : Std.HashMap (Nat × Nat × Nat × SyncScope) UInt64 := {}
  sgBar : Std.HashMap (Nat × Nat × Nat × SyncScope) UInt64 := {}


def FTrackMask.addFence (ft : FTrackMask) (g j : Nat) (sc : SyncScope) (m : UInt64) :
    FTrackMask :=
  if m == 0 then ft
  else
    { ft with
      th := hmOr ft.th (g, j, sc) m
      tgSeen := hmOr ft.tgSeen (g, sc) m
      sgSeen := hmOr ft.sgSeen (g, j / SIMD, j % SIMD, sc) m }


def FTrackMask.onBar (ft : FTrackMask) (g : Nat) (part : Option (Array Bool)) : FTrackMask :=
  match part with
  | none =>
    let b := hmOr ft.tgBar (g, .thread) (ft.tgSeen.getD (g, .thread) 0)
    let b := hmOr b (g, .threadgroup) (ft.tgSeen.getD (g, .threadgroup) 0)
    let b := hmOr b (g, .device) (ft.tgSeen.getD (g, .device) 0)
    { ft with tgBar := b }
  | some ps => Id.run do
    let mut b := ft.tgBarTh
    for sc in [SyncScope.thread, .threadgroup, .device] do
      let mut uMask : UInt64 := 0
      for th in [0:ps.size] do
        if ps.getD th false then
          uMask := uMask ||| ft.th.getD (g, th, sc) 0
      if uMask != 0 then
        for th in [0:ps.size] do
          if ps.getD th false then
            b := hmOr b (g, th, sc) uMask
    return { ft with tgBarTh := b }


def FTrackMask.onSgBar (ft : FTrackMask) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) :
    FTrackMask :=
  if !isMemBar || mask == 0 then ft
  else Id.run do
    let mut b := ft.sgBar
    for sc in [SyncScope.thread, .threadgroup, .device] do
      let mut uMask : UInt64 := 0
      for l in [0:SIMD] do
        if laneInMask mask l then
          uMask := uMask ||| ft.sgSeen.getD (g, sg, l, sc) 0
      if uMask != 0 then
        for l in [0:SIMD] do
          if laneInMask mask l then
            b := hmOr b (g, sg, l, sc) uMask
    return { ft with sgBar := b }


def FTrackMask.mask (ft : FTrackMask) (g j : Nat) (sc : SyncScope) : UInt64 :=
  ft.th.getD (g, j, sc) 0 ||| ft.tgBar.getD (g, sc) 0 |||
    ft.tgBarTh.getD (g, j, sc) 0 ||| ft.sgBar.getD (g, j / SIMD, j % SIMD, sc) 0


private structure PubMask where
  dev : Std.HashMap Fp UInt64 := {}
  tg : Std.HashMap (Fp × Nat) UInt64 := {}
  th : Std.HashMap (Fp × Nat × Nat) UInt64 := {}


def PubMask.add (P : PubMask) (sw : SyncScope) (gw tw : Nat) (fp : Fp) (m : UInt64) :
    PubMask :=
  if m == 0 then P
  else match sw with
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
        let hm := P.hit sc a.tg fp
        if hm != 0 then
          P := P.add sc a.tg a.th fp hm
    | .acc a _ .device false =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        let hm := P.th.getD (fp, a.tg, a.th) 0
        if hm != 0 then
          P := P.add .device a.tg a.th fp hm
    | _ => pure ()
  return P


/-- One bit-parallel forward propagation pass of `OverHb u sp` across up to 64 sources:
propagates `Po`, `BarOrd sp`, `SgBarOrd sp`, RMW + `po-loc` release sequences, and `OverSw sp`
via 64-bit `UInt64` bitwise OR. -/
private def propStepBatch (u : Array SyncItem) (sp : Nat) (bits : Array UInt64) :
    Array UInt64 × Bool := Id.run do
  let n := u.size
  let mut bits := bits
  let mut changed := false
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
  -- Pass 1: propagate IntraOrd and collect published releases per lane
  for h : j in [0:n] do
    let x := u[j]
    let cur := inBits bits j
    let hitPo := match x.thread? with | some p => seenTh.getD p 0 | none => 0
    let hitBar := barTgAll.getD x.tg 0 ||| match x.thread? with
      | none => barNonTh.getD x.tg 0
      | some (_, th) => barTh.getD (x.tg, th) 0
    let hitSg := match x.simdLane? with | some p => barSg.getD p 0 | none => 0
    let rj := cur ||| hitPo ||| hitBar ||| hitSg
    if rj != cur then
      bits := bits.setIfInBounds j rj
      changed := true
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
        | none =>
          let sg := seenTg.getD g 0
          if sg != 0 then barTgAll := hmOr barTgAll g sg
        | some ps =>
          let mut uMask := seenNonTh.getD g 0
          for th in [0:ps.size] do
            if ps.getD th false then
              uMask := uMask ||| seenTh.getD (g, th) 0
          if uMask != 0 then
            barNonTh := hmOr barNonTh g uMask
            for th in [0:ps.size] do
              if ps.getD th false then
                barTh := hmOr barTh (g, th) uMask
      ft := ft.onBar g part
    | .sgBar g sg fl imb mask =>
      if imb && flagsCover fl sp && mask != 0 then
        let mut uMask : UInt64 := 0
        for l in [0:SIMD] do
          if laneInMask mask l then
            uMask := uMask ||| seenSg.getD (g, sg, l) 0
        if uMask != 0 then
          for l in [0:SIMD] do
            if laneInMask mask l then
              barSg := hmOr barSg (g, sg, l) uMask
      ft := ft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if isRel o && flagsCover fl sp && rj != 0 then ft := ft.addFence g th sc rj
    | .acc a o s0 _ =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        for sc in [SyncScope.threadgroup, .device] do
          let rm := (if isRel o && s0 == sc then rj else 0) ||| ft.mask a.tg a.th sc
          if rm != 0 then
            P := P.add sc a.tg a.th fp rm
  -- Close PubMask under atomic RMW and same-thread po-loc release sequences (4 passes)
  P := propRmwPubMaskOnce u (propRmwPubMaskOnce u (propRmwPubMaskOnce u (propRmwPubMaskOnce u P)))
  -- Pass 2: propagate OverSw from P to acquired atomic reads and subsequent acquire fences
  let mut aft : FTrackMask := {}
  for h : j in [0:n] do
    match u[j] with
    | .bar g _ part => aft := aft.onBar g part
    | .sgBar g sg _ imb mask => aft := aft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if isAcq o && flagsCover fl sp then
        let hm := aft.mask g th sc
        if hm != 0 then
          let cur := inBits bits j
          let nxt := cur ||| hm
          if nxt != cur then
            bits := bits.setIfInBounds j nxt
            changed := true
    | .acc b o s0 _ =>
      if b.atomic then
        let fp : Fp := (b.loc, b.size)
        for sr in [SyncScope.threadgroup, .device] do
          let hm := P.hit sr b.tg fp
          if hm != 0 then
            if isAcq o && s0 == sr then
              let cur := inBits bits j
              let nxt := cur ||| hm
              if nxt != cur then
                bits := bits.setIfInBounds j nxt
                changed := true
            aft := aft.addFence b.tg b.th sr hm
  return (bits, changed)


private def reachBatchLoop (u : Array SyncItem) (sp : Nat) : Nat → Array UInt64 → Array UInt64
  | 0, bits => bits
  | fuel + 1, bits =>
    let (bits', changed) := propStepBatch u sp bits
    if changed then reachBatchLoop u sp fuel bits' else bits'


/-- Compute forward closures of up to 64 sources in parallel under `OverHb u sp` using 64-bit
bitmasks (untrusted; extracted cuts are verified by `checkCutB`). Lane `l < min srcs.size 64`
tracks reachability from `srcs[l]`. -/
def reachOverHbBatch (u : Array SyncItem) (srcs : Array Nat) (maxIter : Nat := 64)
    (sp : Nat := 1) : Array UInt64 :=
  let limit := min srcs.size 64
  let bits0 := Id.run do
    let mut b := Array.replicate u.size (0 : UInt64)
    for l in [0:limit] do
      if h : l < srcs.size then
        let src := srcs[l]
        b := b.setIfInBounds src (inBits b src ||| bitOf l)
    return b
  reachBatchLoop u sp maxIter bits0


/-- Extract bit `lane` (`< 64`) from a bit-parallel reachability array as a Boolean cut. -/
def extractBatchCut (bits : Array UInt64) (lane : Nat) : Array Bool :=
  if lane < 64 then
    let mask := bitOf lane
    bits.map fun m => (m &&& mask) != 0
  else Array.replicate bits.size false


/-- Accesses `i < k` conflict on byte `x`: both cover `x`, at least one writes, not exempted by
`atomicSyncExempt`, either cross-threadgroup device memory or same-threadgroup distinct SIMD groups. -/
def racySyncB (u : Array SyncItem) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ sa _), some (.acc b _ sb _) =>
    decide (i < k) && a.covers x && b.covers x && (a.write || b.write) &&
      !atomicSyncExempt a b sa sb &&
      ((a.tg != b.tg && x.space == 1) || (a.tg == b.tg && a.th / SIMD != b.th / SIMD))
  | _, _ => false


/-- Accesses `i < k` form a same-SIMD-group atomic conflict on byte `x`: distinct threads in the
same SIMD group, covering `x`, at least one writing, at least one atomic (`a.atomic || b.atomic`),
not exempted by `atomicSyncExempt` (atomic-vs-plain, mixed-size atomic, or narrow/thread-scope
atomic). Identifiable for `SUSPECT` reporting; never promoted to `CONFIRMED` by `racySyncB`. -/
def sameSimdAtomicConflict (u : Array SyncItem) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ sa _), some (.acc b _ sb _) =>
    decide (i < k) && a.covers x && b.covers x && (a.write || b.write) &&
      (a.atomic || b.atomic) && !atomicSyncExempt a b sa sb &&
      a.tg == b.tg && a.th != b.th && a.th / SIMD == b.th / SIMD
  | _, _ => false


/-- No plain write of byte `x` by the thread of `a` follows from `j` on, up to the next
`x.space`-covering participating barrier of its threadgroup (`interval`) or the end of the run
(`!interval`). -/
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


/-- Write-write non-benign check (identical semantics to `Race.wwOK`). -/
def wwSyncOK (u : Array SyncItem) (whole : Bool) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ _ _), some (.acc b _ _ _) =>
    if a.write && b.write && !a.atomic && !b.atomic then
      let iv := a.tg == b.tg
      lastSyncB u a x iv whole (i + 1) && lastSyncB u b x iv whole (k + 1) &&
        (match a.byteAt x, b.byteAt x with
         | some b1, some b2 => b1 != b2
         | _, _ => false) &&
        u.all fun | .acc c _ _ _ => decide (c.loc.space < 4) | _ => true
    else true
  | _, _ => false


def atClaimSync (u : Array SyncItem) (c : Claim) (i : Nat) : Bool :=
  match u[i]? with
  | some (.acc a _ _ _) => c.at a
  | _ => false


/-- Verified check of candidate pair `p` with separation cuts `R1` (`i ⊀ k`) and `R2` (`k ⊀ i`)
under `OverHb u p.x.space`. -/
def checkPairSyncB (u : Array SyncItem) (whole : Bool) (c : Claim) (p : Pair)
    (R1 R2 : Array Bool) : Bool :=
  racySyncB u p.i p.k p.x && wwSyncOK u whole p.i p.k p.x &&
    (p.mine == p.i || p.mine == p.k) && atClaimSync u c p.mine &&
    checkCutB u p.x.space R1 p.i p.k && checkCutB u p.x.space R2 p.k p.i


/-- Candidate search on `u` (untrusted; `judgeSync` verifies every candidate with `checkPairSyncB`). -/
def searchSync (u : Array SyncItem) (c : Claim) (cap : Nat := 64) : Option (Array Pair × Bool) := Id.run do
  let mut mine : Std.HashMap Loc (Array Nat) := {}
  for h : i in [0:u.size] do
    if let .acc a _ _ _ := u[i] then
      if c.at a then
        for d in [0:min a.size 4096] do
          let x := a.loc.add d
          mine := mine.insert x ((mine.getD x #[]).push i)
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


/-- Scan candidates `idx .. endIdx - 1` against a single batched `reachOverHbBatch` result for
space `sp0`, verifying any apparently unordered candidate with `checkPairSyncB` (falling back
safely to single-source `reachOverHb` if `p.x.space ≠ sp0` or a batched cut fails `checkPairSyncB`). -/
def checkBatchChunk (u : Array SyncItem) (whole : Bool) (c : Claim) (cands : Array Pair)
    (sp0 : Nat) (bits : Array UInt64) (idx endIdx m : Nat) :
    Option (Pair × Array Bool × Array Bool) :=
  let pos := idx + m
  if h : pos < endIdx ∧ pos < cands.size then
    let p := cands[pos]
    let l1 := 2 * m
    let l2 := 2 * m + 1
    if p.x.space == sp0 && (hasBit (inBits bits p.k) l1 || hasBit (inBits bits p.i) l2) then
      checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
    else
      let R1 := extractBatchCut bits l1
      let R2 := extractBatchCut bits l2
      if p.x.space == sp0 && checkPairSyncB u whole c p R1 R2 then
        some (p, R1, R2)
      else if racySyncB u p.i p.k p.x && wwSyncOK u whole p.i p.k p.x &&
          (p.mine == p.i || p.mine == p.k) && atClaimSync u c p.mine then
        let R1' := reachOverHb u p.i 64 p.x.space
        if !inR R1' p.k then
          let R2' := reachOverHb u p.k 64 p.x.space
          if !inR R2' p.i && checkPairSyncB u whole c p R1' R2' then
            some (p, R1', R2')
          else checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
        else checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
      else checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
  else none
termination_by endIdx - (idx + m)


/-- Test candidates in `cands` starting at `idx` in chunks of up to 32 pairs (64 endpoints via
`reachOverHbBatch`), returning the first verified unordered race with certified separation cuts. -/
def findVerified (u : Array SyncItem) (whole : Bool) (c : Claim) (cands : Array Pair)
    (idx : Nat) : Option (Pair × Array Bool × Array Bool) :=
  if h : idx < cands.size then
    let endIdx := min cands.size (idx + 32)
    let sp0 := cands[idx].x.space
    let srcs := Id.run do
      let mut s : Array Nat := Array.mkEmpty ((endIdx - idx) * 2)
      for pos in [idx:endIdx] do
        if hp : pos < cands.size then
          let p := cands[pos]
          s := s.push p.i
          s := s.push p.k
      return s
    let bits := reachOverHbBatch u srcs 64 sp0
    match checkBatchChunk u whole c cands sp0 bits idx endIdx 0 with
    | some res => some res
    | none => findVerified u whole c cands endIdx
  else none
termination_by cands.size - idx
decreasing_by
  have : idx < min cands.size (idx + 32) := by omega
  omega


/-- Judge a race claim on a sync-annotated trace `u` containing fences and/or ordered atomics. -/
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
      else if any then
        .benign "the conflicting accesses are of one SIMD group"
      else
        .none s!"no access of another thread conflicts with the access at line {c.line}"

end AIRLean.Check.SyncRace
