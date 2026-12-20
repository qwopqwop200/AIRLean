import Std.Data.HashMap
import Std.Data.HashSet

/-!
# SIMD access counts of the performance channel

`airlean perf` reports, per IR line, how the lanes of each SIMD group access memory: the 64-byte
segments a device access touches against the fewest it could, and threadgroup accesses whose
lanes all use different words of one bank (the word mod 32). Both effects are measured on M4
(docs/apple-gpu.md 11). An access-set run of the finder (`Sem.Finder`, `Run.access`) with the
case key `access.simd` hands every plain (non-atomic) access of device or threadgroup memory
here: per threadgroup, SIMD group, barrier epoch, IR line and direction, each lane's accesses
in order. Execution is not lock-step, so when every lane of such a group made the same number
of accesses, the k-th access of each lane is taken as one SIMD access (`airlean/report/perf.py`'s former
interpreter machine, `tests/perf_ref.py`). A finished threadgroup is folded into eight counters
per (address space, line, direction) (`Tg.fold`):

0 SIMD accesses, 1 lanes, 2 64-byte segments, 3 their minimum, 4 threadgroup accesses with
every lane on one word mod 32, 5 the most distinct words on one word mod 32, 6 groups not formed
(lanes with different counts, a tainted address, lanes on different allocations), 7 device
segments no other SIMD access of the same SIMD group between the same barriers touches.

Only untainted addresses count. A threadgroup with more than `maxAccesses` lane accesses is not
grouped (`St.dropped`). These are observations of one run, never a verdict.
-/

namespace AIRLean.Sem.PerfFacts

/-- `tests/perf_ref.py:14` (`FACT_MAX_ACCESSES`): lane accesses kept per threadgroup. -/
def maxAccesses : Nat := 2 ^ 18

/-- One lane's access: address space, allocation, offset in the `MTLBuffer` (threadgroup memory:
in the allocation), bytes, whether its address or path is tainted. -/
structure LAcc where
  space : Nat
  alloc : Nat
  off : Nat
  n : Nat
  taint : Bool
  deriving Inhabited

/-- A group's key: SIMD group, barrier epoch, IR line, write. -/
abbrev Key := Nat × Nat × Nat × Bool

/-- One threadgroup's lane accesses: how many, and per key the lanes in order of their first
access, each with its accesses in order. -/
structure Tg where
  count : Nat := 0
  keys : Array Key := #[]
  groups : Std.HashMap Key (Array (Nat × Array LAcc)) := {}
  deriving Inhabited

/-- The run's counts: per (space, line, write) the eight counters; threadgroups not grouped; the
threadgroups still running; the `MTLBuffer` offset of each allocation's byte 0. -/
structure St where
  abase : Std.HashMap Nat Nat := {}
  tgs : Std.HashMap Nat Tg := {}
  lines : Std.HashMap (Nat × Nat × Bool) (Array Nat) := {}
  dropped : Nat := 0
  deriving Inhabited

/-- Record lane `lane`'s access of threadgroup `lin`. -/
def St.record (s : St) (lin sg epoch line lane : Nat) (write : Bool) (a : LAcc) : St :=
  let a := { a with off := a.off + (s.abase.get? a.alloc).getD 0 }
  let (tgs, s) := (s.tgs, { s with tgs := {} })
  let g := (tgs.get? lin).getD {}
  let tgs := tgs.erase lin
  let g := { g with count := g.count + 1 }
  let g := if g.count > maxAccesses then { g with keys := #[], groups := {} } else
    let k : Key := (sg, epoch, line, write)
    let (gs, g) := (g.groups, { g with groups := {} })
    let (lanes, keys) := match gs.get? k with
      | some l => (l, g.keys)
      | none => (#[], g.keys.push k)
    let gs := gs.erase k
    let lanes := match lanes.findIdx? (·.1 == lane) with
      | some i => lanes.modify i fun (l, xs) => (l, xs.push a)
      | none => lanes.push (lane, #[a])
    { g with keys, groups := gs.insert k lanes }
  { s with tgs := tgs.insert lin g }

/-- The minimum 64-byte segments of a set of byte ranges (`[lo, hi)`): their union's length,
rounded up. -/
def minSegs (iv : Array (Nat × Nat)) : Nat := Id.run do
  let iv := iv.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let some f := iv[0]? | return 0
  let mut total := 0
  let mut lo0 := f.1
  let mut hi0 := f.2
  for (lo, hi) in iv do
    if lo > hi0 then
      total := total + hi0 - lo0
      lo0 := lo
    hi0 := max hi0 hi
  return (total + hi0 - lo0 + 63) / 64

/-- Fold the finished threadgroup `g` into the counters (`perf._simd_accesses`). -/
def fold (lines : Std.HashMap (Nat × Nat × Bool) (Array Nat)) (g : Tg) :
    Std.HashMap (Nat × Nat × Bool) (Array Nat) := Id.run do
  let mut lines := lines
  -- per (SIMD group, epoch): how many device SIMD accesses touch each (allocation, segment)
  let mut seen : Std.HashMap (Nat × Nat) (Std.HashMap (Nat × Nat) Nat) := {}
  let mut dev : Array ((Nat × Nat × Bool) × Array (Nat × Nat) × (Nat × Nat)) := #[]
  for key in g.keys do
    let (sg, epoch, line, write) := key
    let lists := ((g.groups.get? key).getD #[]).map (·.2)
    let some l0 := lists[0]? | continue
    let k := l0.size
    let space := (l0[0]?.map (·.space)).getD 0
    let ck := (space, line, write)
    let mut c := (lines.get? ck).getD (Array.replicate 8 0)
    if lists.any (·.size != k) then
      lines := lines.insert ck (c.modify 6 (· + 1))
      continue
    for i in [0:k] do
      let acc := lists.map (·[i]!)
      let a0 := acc[0]!
      if acc.any fun x => x.taint || x.alloc != a0.alloc then
        c := c.modify 6 (· + 1)
        continue
      c := (c.modify 0 (· + 1)).modify 1 (· + acc.size)
      if space == 1 then
        let mut segs : Std.HashSet (Nat × Nat) := {}
        for x in acc do
          for s in [x.off / 64 : (x.off + x.n - 1) / 64 + 1] do
            segs := segs.insert (a0.alloc, s)
        c := (c.modify 2 (· + segs.size)).modify 3 (· + minSegs (acc.map fun x => (x.off, x.off + x.n)))
        let at_ := (sg, epoch)
        let cnt := segs.fold (fun m s => m.insert s ((m.getD s 0) + 1)) ((seen.get? at_).getD {})
        seen := seen.insert at_ cnt
        dev := dev.push (ck, segs.toArray, at_)
      else if acc.all fun x => x.n ≤ 4 && x.off / 4 == (x.off + x.n - 1) / 4 then
        let words := (acc.foldl (fun (h : Std.HashSet Nat) x => h.insert (x.off / 4)) {}).toArray
        let banks := words.foldl (fun (h : Std.HashSet Nat) w => h.insert (w % 32)) {}
        if words.size > 1 && banks.size == 1 then
          c := (c.modify 4 (· + 1)).modify 5 (max · words.size)
    lines := lines.insert ck c
  for (ck, segs, at_) in dev do
    let n := (seen.get? at_).getD {}
    let u := segs.foldl (fun a s => if n.getD s 0 == 1 then a + 1 else a) 0
    lines := lines.insert ck (((lines.get? ck).getD (Array.replicate 8 0)).modify 7 (· + u))
  return lines

/-- Threadgroup `lin` finished: its accesses are folded, or it counts as not grouped. -/
def St.finish (s : St) (lin : Nat) : St :=
  match s.tgs.get? lin with
  | none => s
  | some g =>
    let s := { s with tgs := s.tgs.erase lin }
    if g.count > maxAccesses then { s with dropped := s.dropped + 1 }
    else { s with lines := fold s.lines g }

end AIRLean.Sem.PerfFacts
