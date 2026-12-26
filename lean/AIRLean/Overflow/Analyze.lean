import AIRLean.Overflow.CheckDefs
import AIRLean.Overflow.Run
import AIRLean.Overflow.Lower

/-!
# The overflow analysis

An interval fixpoint over the lowered program (join, widening to thresholds at the type
bounds, two narrowing rounds), the greatest clean register set, and one verdict per access.
None of this is trusted: `verdicts` only reports `clean` when `checkProg` and `cleanOK`
(`Overflow.Check`) accept the invariant and the set, so a clean access is covered by
`acc_exact`. Wraps are found by running threads (`Overflow.Run`, `run_sound`).
-/

namespace AIRLean.Overflow

def initAS (n : Nat) : AS := Array.replicate n (some ⟨0, 0⟩)
/-- Unreachable: register 0, never written, has an empty interval. -/
def botAS (n : Nat) : AS := (Array.replicate n none).setIfInBounds 0 (some ⟨1, 0⟩)

def thresholds : Array Int :=
  #[-(2 ^ 63), -(2 ^ 40), -(2 ^ 32), -(2 ^ 31), -(2 ^ 16), -(2 ^ 15), -256, -1, 0, 1, 255,
    2 ^ 15 - 1, 2 ^ 16 - 1, 2 ^ 31 - 1, 2 ^ 32 - 1, 2 ^ 40 - 1, 2 ^ 63 - 1, 2 ^ 64 - 1]

private def collectCondConsts (c : Cond) (acc : Array Int) : Array Int :=
  match c with
  | .cmp _ _ a b =>
    let acc := match a with | .k v => acc.push (v - 1) |>.push v |>.push (v + 1) | .r _ => acc
    match b with | .k v => acc.push (v - 1) |>.push v |>.push (v + 1) | .r _ => acc
  | .and c d | .or c d => collectCondConsts d (collectCondConsts c acc)
  | .not c => collectCondConsts c acc
  | .lit _ => acc
  | .rng _ lo hi => (acc.push lo).push hi

/-- Collect program integer constants (bounded to 256 extra thresholds) merged with base
thresholds, sorted ascending and deduplicated, for sharper loop widening. -/
def progThresholds (p : Prog) : Array Int := Id.run do
  let mut extra : Std.HashSet Int := {}
  let add (s : Std.HashSet Int) (v : Int) : Std.HashSet Int :=
    if s.size < 256 then s.insert v else s
  let addOpnd (s : Std.HashSet Int) : Opnd → Std.HashSet Int
    | .k v => add s v
    | .r _ => s
  for b in p.blocks do
    for i in b.ins do
      if extra.size ≥ 256 then break
      match i with
      | .ring _ _ a b | .anch _ _ _ a b => extra := addOpnd (addOpnd extra a) b
      | .sext _ _ a | .zext _ _ a | .copy _ a | .acc _ a => extra := addOpnd extra a
      | .setc _ c | .assume c =>
        for v in collectCondConsts c #[] do extra := add extra v
      | .select _ c a b =>
        extra := addOpnd (addOpnd extra a) b
        for v in collectCondConsts c #[] do extra := add extra v
      | .havoc _ lo hi => extra := add (add extra lo) hi
    for (c, e) in b.term do
      if extra.size ≥ 256 then break
      for v in collectCondConsts c #[] do extra := add extra v
      for (_, a) in e.moves do extra := addOpnd extra a
  let mut all := thresholds
  for v in extra do all := all.push v
  all := all.qsort (· < ·)
  let mut dedup : Array Int := #[]
  for v in all do
    if dedup.isEmpty || dedup.back! != v then
      dedup := dedup.push v
  return dedup

def widenAV (ts : Array Int) (old new : AV) : AV :=
  match old, new with
  | some o, some n =>
    if o.hi < o.lo then new else
    let lo := if n.lo < o.lo then ts.reverse.find? (· ≤ n.lo) else some o.lo
    let hi := if o.hi < n.hi then ts.find? (n.hi ≤ ·) else some o.hi
    match lo, hi with
    | some lo, some hi => some ⟨lo, hi⟩
    | _, _ => none
  | _, _ => none

def joinAS (X Y : AS) : AS := X.zipWith AV.join Y
def widenAS (ts : Array Int) (X Y : AS) : AS := X.zipWith (widenAV ts) Y

structure Fix where
  inv : Array AS
  reached : Array Bool
  iters : Nat
  ok : Bool

def edgeStates (p : Prog) (inv : Array AS) (b : Nat) : List (Nat × AS) :=
  let ins := p.insOf b
  let A := absAt (inv.getD b #[]) ins ins.size
  (p.termOf b).filterMap fun (c, e) =>
    (refine A c true).map fun A' => (e.tgt, moveAbs A' e.moves)

/-- Worklist iteration with widening after two visits of a block. -/
def fixpoint (p : Prog) (maxIter : Nat := 200000) : Fix := Id.run do
  let n := p.blocks.size
  let ts := progThresholds p
  let mut inv := (Array.replicate n (botAS p.nregs)).setIfInBounds 0 (initAS p.nregs)
  let mut reached := (Array.replicate n false).setIfInBounds 0 true
  let mut visits := Array.replicate n 0
  let mut work : Array Nat := #[0]
  let mut queued := (Array.replicate n false).setIfInBounds 0 true
  let mut iters := 0
  while !work.isEmpty do
    if iters ≥ maxIter then return ⟨inv, reached, iters, false⟩
    iters := iters + 1
    let b := work.back!
    work := work.pop
    queued := queued.setIfInBounds b false
    for (t, Y) in edgeStates p inv b do
      if t ≥ n then continue
      if !reached[t]! then
        inv := inv.setIfInBounds t Y
        reached := reached.setIfInBounds t true
      else
        let old := inv[t]!
        if leqAS old Y then continue
        let J := joinAS old Y
        inv := inv.setIfInBounds t (if visits[t]! > 2 then widenAS ts old J else J)
      visits := visits.modify t (· + 1)
      if !queued[t]! then
        work := work.push t
        queued := queued.setIfInBounds t true
  return ⟨inv, reached, iters, true⟩

/-- One narrowing round: each block's state is the join of what its edges bring. -/
def narrow (p : Prog) (f : Fix) : Array AS := Id.run do
  let n := p.blocks.size
  let mut acc : Array (Option AS) := (Array.replicate n none).setIfInBounds 0 (some (initAS p.nregs))
  for b in [0:n] do
    if !f.reached[b]! then continue
    for (t, Y) in edgeStates p f.inv b do
      if t ≥ n then continue
      acc := acc.setIfInBounds t (some (match acc[t]! with
        | some X => joinAS X Y
        | none => Y))
  return (acc.zip f.inv).map fun (a, old) => a.getD old

/-! ### Clean registers and verdicts -/

def Ins.dst : Ins → Option Nat
  | .ring _ d _ _ | .sext d _ _ | .zext d _ _ | .anch _ d _ _ _ | .copy d _ | .setc d _
  | .select d _ _ _ | .havoc d _ _ => some d
  | _ => none

def Cond.srcs : Cond → List Opnd
  | .cmp _ _ a b => [a, b]
  | .and c d | .or c d => c.srcs ++ d.srcs
  | .not c => c.srcs
  | .lit _ => []
  | .rng a _ _ => [a]

def Ins.srcs : Ins → List Opnd
  | .ring _ _ a b | .anch _ _ _ a b | .select _ _ a b => [a, b]
  | .sext _ _ a | .zext _ _ a | .copy _ a => [a]
  | _ => []

def Ins.sliceSrcs : Ins → List Opnd
  | .ring _ _ a b | .anch _ _ _ a b => [a, b]
  | .sext _ _ a | .zext _ _ a | .copy _ a => [a]
  | .setc _ c => c.srcs
  | .select _ c a b => a :: b :: c.srcs
  | _ => []

def Opnd.reg? : Opnd → Option Nat
  | .r i => some i
  | .k _ => none

/-- Per instruction of a block: whether its `sext`/`zext`/anchored operands fit, and the abstract
state at each access (as `(id, offset interval, fits in 64 signed bits)`). -/
def scanBlock (A0 : AS) (ins : Array Ins) : Array Bool × Array (Nat × AV) := Id.run do
  let mut A := A0
  let mut fits := #[]
  let mut accs := #[]
  for i in ins do
    fits := fits.push (match i with
      | .sext _ w a => fitsS w (a.av A)
      | .zext _ w a => fitsU w (a.av A)
      | .anch op _ w a b => anchFits op w (a.av A) (b.av A)
      | _ => true)
    if let .acc id a := i then accs := accs.push (id, a.av A)
    A := xfer A i
  return (fits, accs)

structure Site where
  blk : Nat
  pc : Nat
  deriving Inhabited

/-- The greatest set of registers whose definitions only read the set and whose extensions fit. -/
def cleanSet (p : Prog) (fits : Array (Array Bool)) : Array Bool := Id.run do
  let mut defs : Array (Nat × List Opnd × Bool) := #[]
  for b in [0:p.blocks.size] do
    let ins := p.insOf b
    for pc in [0:ins.size] do
      let i := ins[pc]!
      if let some d := i.dst then
        defs := defs.push (d, i.srcs, (fits[b]!).getD pc true)
    for (_, e) in p.termOf b do
      for (d, a) in e.moves do defs := defs.push (d, [a], true)
  let mut C := Array.replicate p.nregs true
  let mut changed := true
  while changed do
    changed := false
    for (d, srcs, ok) in defs do
      if C.getD d false && !(ok && srcs.all (inC C)) then
        C := C.setIfInBounds d false
        changed := true
  return C

structure AccVerdict where
  info : AccInfo
  /-- The offset register is in the checked clean set (`clean_sound`): no narrow value on its
  computation wrapped, so the IR offset is the exact one modulo 2^64. -/
  clean : Bool
  /-- Also inside 64 signed bits (`acc_exact`: the IR offset is the exact one). -/
  fits64 : Bool
  off : AV
  /-- IR lines of `sext`/`zext` and anchored operations in the offset's computation whose
  operands may not fit. -/
  points : List Nat
  /-- `nsw`/`nuw` flags of ring operations in the offset's computation (or `"slice-truncated"`
  when the backward slice hit its step limit, failing closed on `DEFINITE`). -/
  flags : List String
  /-- Whether the backward dependency slice hit its step limit and was truncated. -/
  truncated : Bool := false
  deriving Inhabited

/-- What the offset register of an access is computed from (backwards through definitions
and phi moves), together with whether the traversal was truncated at the step budget. -/
def slice (p : Prog) (sites : Std.HashMap Nat (List (Option Site × List Opnd))) (r : Nat) :
    List Site × Bool := Id.run do
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert r
  let mut work := [r]
  let mut out := []
  let mut steps := 0
  while !work.isEmpty && steps < 200000 do
    steps := steps + 1
    match work with
    | [] => break
    | x :: rest =>
      work := rest
      for (site, srcs) in sites.getD x [] do
        if let some s := site then out := s :: out
        for a in srcs do
          if let some y := a.reg? then
            if !seen.contains y then
              seen := seen.insert y
              work := y :: work
  let _ := p
  return (out, !work.isEmpty)

structure Result where
  checked : Bool
  iters : Nat
  accs : Array AccVerdict

def verdicts (l : Lowered) : Result := Id.run do
  let p := l.prog
  let f := fixpoint p
  let mut inv := f.inv
  let mut checked := f.ok && checkProg p inv
  if checked then
    let mut cur := f
    for _ in [0:2] do
      let nv := narrow p cur
      if checkProg p nv then
        inv := nv
        cur := { cur with inv := nv }
      else break
  let mut fits := #[]
  let mut accAt : Std.HashMap Nat AV := {}
  for b in [0:p.blocks.size] do
    let (fb, ab) := scanBlock (inv.getD b #[]) (p.insOf b)
    fits := fits.push fb
    for (id, v) in ab do accAt := accAt.insert id v
  let C := cleanSet p fits
  checked := checked && cleanOK p inv C
  let mut sites : Std.HashMap Nat (List (Option Site × List Opnd)) := {}
  for b in [0:p.blocks.size] do
    let ins := p.insOf b
    for pc in [0:ins.size] do
      if let some d := ins[pc]!.dst then
        sites := sites.insert d ((some ⟨b, pc⟩, ins[pc]!.sliceSrcs) :: sites.getD d [])
    for (_, e) in p.termOf b do
      for (d, a) in e.moves do sites := sites.insert d ((none, [a]) :: sites.getD d [])
  let mut out := #[]
  for a in l.accs do
    let off := accAt.getD a.id none
    -- `accClean` at the access is `clean && fits64`: `off` is `a.off.av` of the state there
    let clean := checked && inC C a.off
    let (ss, truncated) := match a.off with
      | .r r => slice p sites r
      | .k _ => ([], false)
    let points := ss.filterMap fun s =>
      if (fits.getD s.blk #[]).getD s.pc true then none
      else some ((l.lines.getD s.blk #[]).getD s.pc 0)
    let flags := ss.foldl (fun acc s =>
      match (p.insOf s.blk)[s.pc]? with
      | some (.ring _ _ _ _) | some (.anch .shl _ _ _ _) => acc ++ ((l.flags.getD s.blk #[]).getD s.pc [])
      | _ => acc) []
    let flags := if truncated then "slice-truncated" :: flags else flags
    out := out.push ⟨a, clean, clean && fitsS 64 off, off, points.eraseDups, flags.eraseDups, truncated⟩
  return ⟨checked, f.iters, out⟩

/-- Backward register dependency slice per access id (used to match non-rematted DemandedBits
guard sites to the accesses that actually depend on them). -/
def accSliceRegs (l : Lowered) : Std.HashMap Nat (Std.HashSet Nat) := Id.run do
  let p := l.prog
  let mut sites : Std.HashMap Nat (List (List Opnd)) := {}
  for b in [0:p.blocks.size] do
    let ins := p.insOf b
    for pc in [0:ins.size] do
      if let some d := ins[pc]!.dst then
        sites := sites.insert d (ins[pc]!.sliceSrcs :: sites.getD d [])
    for (_, e) in p.termOf b do
      for (d, a) in e.moves do sites := sites.insert d ([a] :: sites.getD d [])
  let mut out : Std.HashMap Nat (Std.HashSet Nat) := {}
  for a in l.accs do
    let regs : Std.HashSet Nat := match a.off with
      | .k _ => {}
      | .r r => Id.run do
        let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert r
        let mut work := [r]
        let mut steps := 0
        while !work.isEmpty && steps < 200000 do
          steps := steps + 1
          match work with
          | [] => break
          | x :: rest =>
            work := rest
            for srcs in sites.getD x [] do
              for src in srcs do
                if let some y := src.reg? then
                  if !seen.contains y then
                    seen := seen.insert y
                    work := y :: work
        return seen
    out := out.insert a.id regs
  return out

end AIRLean.Overflow
