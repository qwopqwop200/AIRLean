import Std.Data.HashMap
import Std.Data.HashSet

/-! SIMD access counts of the performance channel (`airlean perf`). -/

namespace AIRLean.Sem.PerfFacts

def maxAccesses : Nat := 2 ^ 18

structure LAcc where
  space : Nat
  alloc : Nat
  off : Nat
  n : Nat
  taint : Bool
  deriving Inhabited

abbrev Key := Nat × Nat × Nat × Bool

structure Tg where
  count : Nat := 0
  keys : Array Key := #[]
  groups : Std.HashMap Key (Array (Nat × Array LAcc)) := {}
  deriving Inhabited

structure St where
  abase : Std.HashMap Nat Nat := {}
  tgs : Std.HashMap Nat Tg := {}
  lines : Std.HashMap (Nat × Nat × Bool) (Array Nat) := {}
  dropped : Nat := 0
  deriving Inhabited

def St.record (s : St) (lin sg epoch line lane : Nat) (write : Bool) (a : LAcc) : St :=
  let a := { a with off := a.off + (s.abase.get? a.alloc).getD 0 }
  let (tgs, s) := (s.tgs, { s with tgs := {} })
  let g := { (tgs.get? lin).getD {} with count := ((tgs.get? lin).getD {}).count + 1 }
  let tgs := tgs.erase lin
  let g := if g.count > maxAccesses then { g with keys := #[], groups := {} } else
    let k : Key := (sg, epoch, line, write)
    let (gs, g) := (g.groups, { g with groups := {} })
    let (lanes, keys) := match gs.get? k with | some l => (l, g.keys) | none => (#[], g.keys.push k)
    let lanes := match lanes.findIdx? (·.1 == lane) with
      | some i => lanes.modify i fun (l, xs) => (l, xs.push a)
      | none => lanes.push (lane, #[a])
    { g with keys, groups := (gs.erase k).insert k lanes }
  { s with tgs := tgs.insert lin g }

def minSegs (iv : Array (Nat × Nat)) : Nat := Id.run do
  let iv := iv.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let some (lo0, hi0) := iv[0]? | return 0
  let mut total := 0; let mut lo0 := lo0; let mut hi0 := hi0
  for (lo, hi) in iv do
    if lo > hi0 then total := total + hi0 - lo0; lo0 := lo
    hi0 := max hi0 hi
  return (total + hi0 - lo0 + 63) / 64

def fold (lines : Std.HashMap (Nat × Nat × Bool) (Array Nat)) (g : Tg) :
    Std.HashMap (Nat × Nat × Bool) (Array Nat) := Id.run do
  let mut lines := lines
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
    if lists.any (·.size != k) then lines := lines.insert ck (c.modify 6 (· + 1)); continue
    for i in [0:k] do
      let acc := lists.map (·[i]!)
      let a0 := acc[0]!
      if acc.any fun x => x.taint || x.alloc != a0.alloc then c := c.modify 6 (· + 1); continue
      c := (c.modify 0 (· + 1)).modify 1 (· + acc.size)
      if space == 1 then
        let mut segs : Std.HashSet (Nat × Nat) := {}
        for x in acc do
          for s in [x.off / 64 : (x.off + x.n - 1) / 64 + 1] do segs := segs.insert (a0.alloc, s)
        c := (c.modify 2 (· + segs.size)).modify 3 (· + minSegs (acc.map fun x => (x.off, x.off + x.n)))
        let at_ := (sg, epoch)
        seen := seen.insert at_ (segs.fold (fun m s => m.insert s ((m.getD s 0) + 1)) ((seen.get? at_).getD {}))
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

def St.finish (s : St) (lin : Nat) : St :=
  match s.tgs.get? lin with
  | none => s
  | some g =>
    let s := { s with tgs := s.tgs.erase lin }
    if g.count > maxAccesses then { s with dropped := s.dropped + 1 } else { s with lines := fold s.lines g }

end AIRLean.Sem.PerfFacts
