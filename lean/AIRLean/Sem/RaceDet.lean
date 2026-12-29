import AIRLean.Sem.MonitorCore
import AIRLean.Sem.Group

/-!
# Race detection of the stage B finder (`Machine.rec`)

Per 4-byte word of a tracked allocation, records accesses (`WordSlot`) and compares each access
against other threads' records (`access`, `recWord`, `conflict`): same-TG / cross-TG races,
same-value writes, test-and-set flags, deferred write/write races (`flushWW`), SIMD-group
collective ordering, and two-level atomic/fence/barrier happens-before vector clocks (`HB`).
-/

namespace AIRLean.Sem.RaceDet
open AIRLean.IR AIRLean.Sem

abbrev Wit := Dim3 × Dim3

structure Rec where
  tg : Nat
  th : Nat
  wit : Wit
  epoch : Nat
  mask : UInt8
  write : Bool
  atomic : Bool
  line : Nat
  taint : Bool
  phase : Nat
  snap : UInt32
  mep : Nat := 0
  clk : Nat := 0
  off : Nat := 0
  size : Nat := 4
  scope : Nat := 2
  isIb : Bool := false
  deriving Inhabited

inductive Tmpl where
  | tg | tgSame | tgSg | tgFlag | dev | devSame | devFlag | tgHb | devHb | memflags
  deriving Inhabited, BEq, Repr

def Tmpl.name : Tmpl → String
  | .tg => "tg" | .tgSame => "tg_same" | .tgSg => "tg_sg" | .tgFlag => "tg_flag"
  | .dev => "dev" | .devSame => "dev_same" | .devFlag => "dev_flag"
  | .tgHb => "tg_hb" | .devHb => "dev_hb" | .memflags => "memflags"

inductive Suffix where
  | none | unused | use (what : String) (alloc : Option Nat) (line : Nat) | wwFull | wwBenign | wwAread
  deriving Inhabited

def Suffix.name : Suffix → String
  | .none => "" | .unused => "unused" | .use .. => "use"
  | .wwFull => "ww_full" | .wwBenign => "ww_benign" | .wwAread => "ww_aread"

structure Info where
  tmpl : Tmpl
  line : Nat
  wit : Wit
  other : Wit
  write : Bool
  atomic : Bool
  rwrite : Bool
  ratomic : Bool
  rline : Nat
  syncNote : Bool := false
  aread : Bool := false
  full : Bool := false
  relaxed : Bool := false
  alloc : Nat
  wordOff : Nat
  suffix : Suffix := .none
  deriving Inhabited

def Info.device (i : Info) : Bool :=
  i.tmpl == .dev || i.tmpl == .devSame || i.tmpl == .devFlag || i.tmpl == .devHb

def Info.benign (i : Info) : Bool :=
  !i.full && (((i.tmpl == .tgSame || i.tmpl == .devSame) && !i.aread) ||
    i.tmpl == .tgFlag || i.tmpl == .devFlag || i.suffix matches .wwBenign)

def Info.rule (i : Info) : String :=
  if i.suffix matches .wwBenign then "" else if i.relaxed then "race-relaxed-flag"
  else if i.device then "race-device" else "race-threadgroup"

structure Out where
  info : Info
  definite : Bool
  deferrable : Bool := false
  deriving Inhabited

structure Cfg where
  maxRecs : Nat := 256
  flags : Std.HashMap Nat Nat := {}
  unsure : Std.HashSet Nat := {}
  usesAtomics : Bool := false
  strict : Bool := false
  trkR : Std.HashSet Nat := {}
  trkW : Std.HashSet Nat := {}
  ibAllocs : Std.HashSet Nat := {}
  deriving Inhabited

/-! ## Happens-before vector clocks (`HB`, `syncAtomic`, `syncFence`, `barrier`, `hbLevel`) -/

inductive FrClks where | empty | one (th clk : Nat) | many (m : Std.HashMap Nat Nat) deriving Inhabited

def FrClks.get? (c : FrClks) (th : Nat) : Option Nat := match c with
  | .empty => none | .one t v => if t == th then some v else none | .many m => m.get? th

def FrClks.insertMax (c : FrClks) (th clk : Nat) : FrClks := match c with
  | .empty => .one th clk
  | .one t v => if t == th then .one t (max v clk) else .many ((({} : Std.HashMap Nat Nat).insert t v).insert th clk)
  | .many m => if (m.get? th).all (· < clk) then .many (m.insert th clk) else .many m

def FrClks.join (a b : FrClks) : FrClks := match a, b with
  | .empty, y => y | x, .empty => x | x, .one t v => x.insertMax t v
  | .one t v, .many m => (FrClks.many m).insertMax t v
  | .many m1, .many m2 => .many (m2.fold (fun d t c => if (d.get? t).all (· < c) then d.insert t c else d) m1)

structure Fr where
  epoch : Nat
  clks : FrClks := .empty
  deriving Inhabited

inductive VC where | empty | single (tg : Nat) (f : Fr) | many (m : Std.HashMap Nat Fr) deriving Inhabited
instance : EmptyCollection VC := ⟨.empty⟩

def VC.isEmpty : VC → Bool | .empty => true | .single _ _ => false | .many m => m.isEmpty

def VC.get? (vc : VC) (tg : Nat) : Option Fr := match vc with
  | .empty => none | .single k f => if k == tg then some f else none | .many m => m.get? tg

def VC.singleton (tg epoch th clk : Nat) : VC := .single tg { epoch, clks := .one th clk }

def Fr.join (g f : Fr) : Fr :=
  if g.epoch != f.epoch then (if g.epoch > f.epoch then g else f) else { g with clks := g.clks.join f.clks }

private abbrev frUpsert (m : Std.HashMap Nat Fr) (k : Nat) (f : Fr) (left : Bool := true) : Std.HashMap Nat Fr :=
  m.insert k (match m.get? k with | some g => if left then g.join f else f.join g | none => f)

def vcJoin (a b : VC) : VC := match a, b with
  | .empty, y => y | x, .empty => x
  | .single k1 f1, .single k2 f2 =>
    if k1 == k2 then .single k1 (f1.join f2) else .many ((({} : Std.HashMap Nat Fr).insert k1 f1).insert k2 f2)
  | .many m, .single k f => if m.isEmpty then .single k f else .many (frUpsert m k f true)
  | .single k f, .many m => if m.isEmpty then .single k f else .many (frUpsert m k f false)
  | .many m1, .many m2 =>
    if m2.isEmpty then .many m1 else if m1.isEmpty then .many m2
    else .many (m2.fold (fun out k f => frUpsert out k f true) m1)

def vcCovers (vc : VC) (tg epoch th clk : Nat) : Bool := match vc.get? tg with
  | some f => epoch < f.epoch || (epoch == f.epoch && (f.clks.get? th).any (· ≥ clk))
  | none => false

theorem vcCovers_empty (tg epoch th clk : Nat) : vcCovers .empty tg epoch th clk = false := rfl

theorem vcCovers_singleton_iff (tg₁ ep₁ th₁ clk₁ tg₂ ep₂ th₂ clk₂ : Nat) :
    vcCovers (VC.singleton tg₁ ep₁ th₁ clk₁) tg₂ ep₂ th₂ clk₂ = true ↔
      tg₁ = tg₂ ∧ (ep₂ < ep₁ ∨ (ep₂ = ep₁ ∧ th₁ = th₂ ∧ clk₂ ≤ clk₁)) := by
  simp only [vcCovers, VC.singleton, VC.get?, FrClks.get?]
  by_cases htg : tg₁ = tg₂
  · subst htg
    simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, true_and]
    by_cases hth : th₁ = th₂
    · subst hth; simp [Option.any]
    · simp [hth, Option.any]
  · simp [htg]

theorem vcCovers_singleton_self (tg ep th clk : Nat) :
    vcCovers (VC.singleton tg ep th clk) tg ep th clk = true :=
  (vcCovers_singleton_iff ..).mpr ⟨rfl, Or.inr ⟨rfl, rfl, Nat.le_refl _⟩⟩

inductive WordSlot where | empty | one (r0 : Rec) | two (r0 r1 : Rec) | many (rs : Array Rec) deriving Inhabited

def WordSlot.size : WordSlot → Nat | .empty => 0 | .one _ => 1 | .two _ _ => 2 | .many rs => rs.size
def WordSlot.isEmpty : WordSlot → Bool | .empty => true | .one _ | .two _ _ => false | .many rs => rs.isEmpty
def WordSlot.toArray : WordSlot → Array Rec | .empty => #[] | .one r0 => #[r0] | .two r0 r1 => #[r0, r1] | .many rs => rs
def WordSlot.push : WordSlot → Rec → WordSlot
  | .empty, r => .one r | .one r0, r => .two r0 r | .two r0 r1, r => .many #[r0, r1, r] | .many rs, r => .many (rs.push r)

def WordSlot.set! (s : WordSlot) (i : Nat) (r : Rec) : WordSlot := match s, i with
  | .one _, 0 => .one r | .two _ r1, 0 => .two r r1 | .two r0 _, 1 => .two r0 r
  | .many rs, i => .many (rs.set! i r) | s, _ => s

def WordSlot.get! (s : WordSlot) (i : Nat) : Rec := match s, i with
  | .one r0, 0 => r0 | .two r0 _, 0 => r0 | .two _ r1, 1 => r1 | .many rs, i => rs[i]! | _, _ => default

def WordSlot.any (s : WordSlot) (p : Rec → Bool) : Bool := match s with
  | .empty => false | .one r0 => p r0 | .two r0 r1 => p r0 || p r1 | .many rs => rs.any p

def WordSlot.foldl {α : Type} (s : WordSlot) (f : α → Rec → α) (init : α) : α := match s with
  | .empty => init | .one r0 => f init r0 | .two r0 r1 => f (f init r0) r1 | .many rs => rs.foldl f init

theorem WordSlot.size_eq_toArray (s : WordSlot) : s.size = s.toArray.size := by cases s <;> rfl
theorem WordSlot.toArray_push (s : WordSlot) (r : Rec) : (s.push r).toArray = s.toArray.push r := by cases s <;> rfl
theorem WordSlot.any_eq_toArray (s : WordSlot) (p : Rec → Bool) : s.any p = s.toArray.any p := by
  cases s <;> simp [WordSlot.any, WordSlot.toArray]
theorem WordSlot.foldl_eq_toArray {α : Type} (s : WordSlot) (f : α → Rec → α) (init : α) :
    s.foldl f init = s.toArray.foldl f init := by
  cases s <;> simp [WordSlot.foldl, WordSlot.toArray]

structure HB where
  clk : Nat := 0
  vc0 : VC := {}
  vc1 : VC := {}
  pacq0 : VC := {}
  pacq1 : VC := {}
  fvc0 : VC := {}
  fvc1 : VC := {}
  tg3 : VC := {}
  tg1 : VC := {}
  tg8 : VC := {}
  tgW : VC := {}
  tgP3 : VC := {}
  tgP1 : VC := {}
  tgP8 : VC := {}
  tgPW : VC := {}
  tgF3 : VC := {}
  tgF1 : VC := {}
  tgF8 : VC := {}
  tgFW : VC := {}
  deriving Inhabited

abbrev Sem := Nat × Nat × Nat × Bool
def relaxed : Sem := (0, 2, 0, false)
def isAcq (o : Nat) : Bool := o == 2 || o == 4 || o == 5
def isRel (o : Nat) : Bool := o == 3 || o == 4 || o == 5

inductive AKind where | load | store | rmw deriving BEq

structure WW where
  key : UInt64
  epoch : Nat
  lines : Array (Info × Bool) := #[]
  deriving Inhabited

structure St where
  dev : Std.HashMap UInt64 WordSlot := {}
  tgm : Std.HashMap UInt64 WordSlot := {}
  tg : Nat := 0
  epoch : Nat := 0
  phase : Array Nat := #[]
  fired : Array (Array (Nat × UInt32)) := #[]
  raced : Std.HashSet UInt64 := {}
  ww : Array WW := #[]
  wwAt : Std.HashMap UInt64 Nat := {}
  syncTaintTg : Bool := false
  syncTaintDev : Bool := false
  hb : Array HB := #[]
  mep1 : Nat := 0
  mep3 : Nat := 0
  mep8 : Nat := 0
  hasIb : Bool := false
  sync : Std.HashMap (Nat × Nat × Nat) (VC × VC × Option Nat) := {}
  syncTg : Std.HashMap (Nat × Nat × Nat) (VC × VC × VC) := {}
  syncTg8 : Std.HashMap (Nat × Nat × Nat) VC := {}
  rf : Std.HashSet (Nat × Nat) := {}
  aread : Bool := false
  deriving Inhabited

def key (alloc w : Nat) : UInt64 := (alloc.toUInt64 <<< 40) ||| w.toUInt64
def byte (x : UInt32) (i : Nat) : UInt32 := (x >>> (8 * i).toUInt32) &&& 0xFF
def bit (m : UInt8) (i : Nat) : Bool := (m >>> i.toUInt8) &&& 1 == 1

def St.start (S : St) (tg n : Nat) : St :=
  let nsg := (n + 31) / 32 + 1
  { S with tgm := {}, tg, epoch := 0, phase := Array.replicate nsg 0, fired := Array.replicate nsg #[],
           raced := {}, ww := #[], wwAt := {}, syncTaintTg := false, hb := Array.replicate n {},
           syncTg := {}, syncTg8 := {}, mep1 := 0, mep3 := 0, mep8 := 0 }

def St.collective (S : St) (sg : Nat) (lanes : UInt32) (isMemBar : Bool := true) : St :=
  let effLanes : UInt32 := if isMemBar then lanes else 0
  let ph := S.phase.getD sg 0 + 1
  let runs := S.fired.getD sg #[]
  let runs := if runs.back?.any (·.2 == effLanes) then runs else
    let runs := runs.push (ph, effLanes)
    if runs.size > 1024 then runs.extract 512 runs.size else runs
  { S with phase := S.phase.setIfInBounds sg ph, fired := S.fired.setIfInBounds sg runs }

def St.barrier (S : St) (flags : Nat) (hasSync : Bool) (ths : List Nat) (all : Nat) (strict : Bool := false) : St :=
  let S := { S with epoch := S.epoch + 1, syncTaintTg := false,
                    tgm := if strict || all &&& 2 == 0 || (S.hasIb && all &&& 8 == 0) then S.tgm else {},
                    fired := S.fired.map fun _ => #[],
                    mep1 := S.mep1 + (if all &&& 1 != 0 then 1 else 0),
                    mep3 := S.mep3 + (if all &&& 2 != 0 then 1 else 0),
                    mep8 := S.mep8 + (if all &&& 8 != 0 then 1 else 0) }
  if !hasSync then S else
  let get (j lv : Nat) : VC := let h := S.hb.getD j {}; if lv == 0 then h.vc0 else h.vc1
  (if all &&& 1 != 0 then [0, 1] else [1]).foldl (fun S lv =>
    let J := ths.foldl (fun J j => let v := get j lv; if v.isEmpty then J else vcJoin J v) {}
    if J.isEmpty then S
    else { S with hb := ths.foldl (fun hb j =>
      hb.modify j fun h => if lv == 0 then { h with vc0 := J } else { h with vc1 := J }) S.hb }) S

def St.own (S : St) (th lv : Nat) : VC :=
  VC.singleton S.tg
    (if lv == 0 then S.mep1 else if lv == 3 then S.mep3 else if lv == 8 then S.mep8 else S.epoch)
    th (S.hb.getD th {}).clk

private abbrev relClk (cond fcond : Bool) (v own fv : VC) : VC :=
  if cond then vcJoin v own else if fcond then fv else {}

def St.syncAtomic (S : St) (th : Nat) (key : Nat × Nat × Nat) (k : AKind) (sem : Sem) : St :=
  let (order, scope, flags, llvm) := sem
  let devScope := (scope == 2 || scope == 3) && !llvm
  let strong := devScope && flags &&& 1 != 0
  let tgScope := scope == 1 || scope == 2 || scope == 3
  let tgAir := tgScope && !llvm
  let tgStrong3 := tgAir && flags &&& 2 != 0
  let tgStrong1 := tgAir && flags &&& 1 != 0
  let tgStrong8 := tgAir && flags &&& 8 != 0
  let tgKey := (S.tg, key.2.1, key.2.2)
  let ent? := S.sync.get? key
  let tgEnt? := S.syncTg.get? tgKey
  let tg8Ent? := S.syncTg8.get? tgKey
  let acq := isAcq order
  let S := if k != .store then
      let rf := match ent? with
        | some (_, _, last) => if !acq && last.any (· != S.tg) then S.rf.insert (S.tg, th) else S.rf
        | none => S.rf
      { S with aread := true, rf }
    else S
  let h := Id.run do
    let mut h := S.hb.getD th {}
    if k != .store then
      if let some (l0, l1, _) := ent? then
        if !l0.isEmpty then
          if acq && strong then h := { h with vc0 := vcJoin h.vc0 l0 }
          else if devScope then h := { h with pacq0 := vcJoin h.pacq0 l0 }
        if !l1.isEmpty then
          if acq then h := { h with vc1 := vcJoin h.vc1 l1 } else h := { h with pacq1 := vcJoin h.pacq1 l1 }
      if let some (lt3, lt1, ltw) := tgEnt? then
        if !lt3.isEmpty then
          if acq && tgStrong3 then h := { h with tg3 := vcJoin h.tg3 lt3 }
          else if tgAir then h := { h with tgP3 := vcJoin h.tgP3 lt3 }
        if !lt1.isEmpty then
          if acq && tgStrong1 then h := { h with tg1 := vcJoin h.tg1 lt1 }
          else if tgAir then h := { h with tgP1 := vcJoin h.tgP1 lt1 }
        if !ltw.isEmpty then
          if acq && (tgScope || llvm) then h := { h with tgW := vcJoin h.tgW ltw }
          else if tgScope || llvm then h := { h with tgPW := vcJoin h.tgPW ltw }
      if let some lt8 := tg8Ent? then
        if !lt8.isEmpty then
          if acq && tgStrong8 then h := { h with tg8 := vcJoin h.tg8 lt8 }
          else if tgAir then h := { h with tgP8 := vcJoin h.tgP8 lt8 }
    return h
  if k == .load then { S with hb := S.hb.setIfInBounds th h }
  else
  let (e0, e1, _) := ent?.getD ({}, {}, none)
  let (et3, et1, etw) := tgEnt?.getD ({}, {}, {})
  let et8 := tg8Ent?.getD {}
  let rel := isRel order
  let S' := { S with hb := S.hb.setIfInBounds th h }
  let r0 := relClk (rel && strong) devScope h.vc0 (S'.own th 0) h.fvc0
  let r1 := if rel then vcJoin h.vc1 (S'.own th 1) else h.fvc1
  let rt3 := relClk (rel && tgStrong3) tgAir h.tg3 (S'.own th 3) h.tgF3
  let rt1 := relClk (rel && tgStrong1) tgAir h.tg1 (S'.own th 0) h.tgF1
  let rt8 := relClk (rel && tgStrong8) tgAir h.tg8 (S'.own th 8) h.tgF8
  let rtw := relClk (rel && (tgScope || llvm)) (tgScope || llvm) h.tgW (S'.own th 1) h.tgFW
  let (e0, e1) := if k == .store then (r0, r1)
    else (if r0.isEmpty then e0 else vcJoin e0 r0, if r1.isEmpty then e1 else vcJoin e1 r1)
  let (et3, et1, etw) := if k == .store then (rt3, rt1, rtw)
    else (if rt3.isEmpty then et3 else vcJoin et3 rt3, if rt1.isEmpty then et1 else vcJoin et1 rt1,
          if rtw.isEmpty then etw else vcJoin etw rtw)
  let et8 := if k == .store then rt8 else if rt8.isEmpty then et8 else vcJoin et8 rt8
  let h := if rel then { h with clk := h.clk + 1 } else h
  { S with sync := S.sync.insert key (e0, e1, some S.tg),
           syncTg := S.syncTg.insert tgKey (et3, et1, etw),
           syncTg8 := S.syncTg8.insert tgKey et8,
           hb := S.hb.setIfInBounds th h }

def St.syncFence (S : St) (th : Nat) (sem : Sem) : St :=
  let (order, scope, flags, llvm) := sem
  let strong := (scope == 2 || scope == 3) && flags &&& 1 != 0 && !llvm
  let tgScope := scope == 1 || scope == 2 || scope == 3
  let tgStrong3 := tgScope && flags &&& 2 != 0 && !llvm
  let tgStrong1 := tgScope && flags &&& 1 != 0 && !llvm
  let tgStrong8 := tgScope && flags &&& 8 != 0 && !llvm
  let acq := isAcq order
  let rel := isRel order
  let h := S.hb.getD th {}
  let h := if tgStrong3 then
      let h := if acq && !h.tgP3.isEmpty then { h with tg3 := vcJoin h.tg3 h.tgP3 } else h
      if rel then { h with tgF3 := vcJoin h.tg3 (S.own th 3) } else h
    else h
  let h := if tgStrong1 then
      let h := if acq && !h.tgP1.isEmpty then { h with tg1 := vcJoin h.tg1 h.tgP1 } else h
      if rel then { h with tgF1 := vcJoin h.tg1 (S.own th 0) } else h
    else h
  let h := if tgStrong8 then
      let h := if acq && !h.tgP8.isEmpty then { h with tg8 := vcJoin h.tg8 h.tgP8 } else h
      if rel then { h with tgF8 := vcJoin h.tg8 (S.own th 8) } else h
    else h
  let h := if tgScope || llvm then
      let h := if acq && !h.tgPW.isEmpty then { h with tgW := vcJoin h.tgW h.tgPW } else h
      if rel then { h with tgFW := vcJoin h.tgW (S.own th 1) } else h
    else h
  let h := if !(scope == 2 || scope == 3 || llvm) then h else
    let h := if strong then
        let h := if acq && !h.pacq0.isEmpty then { h with vc0 := vcJoin h.vc0 h.pacq0 } else h
        if rel then { h with fvc0 := vcJoin h.vc0 (S.own th 0) } else h
      else h
    let h := if acq && !h.pacq1.isEmpty then { h with vc1 := vcJoin h.vc1 h.pacq1 } else h
    if rel then { h with fvc1 := vcJoin h.vc1 (S.own th 1) } else h
  let h := if rel && (tgScope || llvm) then { h with clk := h.clk + 1 } else h
  { S with hb := S.hb.setIfInBounds th h }

def St.hbLevel (S : St) (space : Nat) (r : Rec) (th : Nat) : Option Nat :=
  let h := S.hb.getD th {}
  if r.tg == S.tg then
    if r.isIb then
      if vcCovers h.tg8 r.tg r.mep r.th r.clk then some 0
      else if vcCovers h.tgW r.tg r.epoch r.th r.clk || vcCovers h.vc1 r.tg r.epoch r.th r.clk then some 1
      else none
    else if space == 3 then
      if vcCovers h.tg3 r.tg r.mep r.th r.clk then some 0
      else if vcCovers h.tgW r.tg r.epoch r.th r.clk || vcCovers h.vc1 r.tg r.epoch r.th r.clk then some 1
      else none
    else if space == 1 then
      if vcCovers h.vc0 r.tg r.mep r.th r.clk || vcCovers h.tg1 r.tg r.mep r.th r.clk then some 0
      else if vcCovers h.vc1 r.tg r.epoch r.th r.clk || vcCovers h.tgW r.tg r.epoch r.th r.clk then some 1
      else none
    else none
  else
    if vcCovers h.vc0 r.tg r.mep r.th r.clk then some 0
    else if vcCovers h.vc1 r.tg r.epoch r.th r.clk then some 1
    else none

def sgOrdered (runs : Array (Nat × UInt32)) (cur p q a b : Nat) : Bool := Id.run do
  let mut e := cur
  for i in [0:runs.size] do
    let (start, lanes) := runs[runs.size - 1 - i]!
    if e ≤ p then return false
    if start ≤ q && (lanes >>> a.toUInt32) &&& 1 == 1 && (lanes >>> b.toUInt32) &&& 1 == 1 then return true
    e := start - 1
  return false

def St.hit (S : St) (alloc off n : Nat) : Bool :=
  if n == 0 then false
  else (List.range ((off + n - 1) / 4 + 1 - off / 4)).any fun i => S.raced.contains (key alloc (off / 4 + i))

structure Access where
  th : Nat
  wit : Wit
  write : Bool
  atomic : Bool
  line : Nat
  taint : Bool
  plain : Bool
  view : Option (Nat × Nat) := none
  off : Nat := 0
  size : Nat := 4
  scope : Nat := 2

def sameValue (r : Rec) (mask : UInt8) (a : Access) (snap : UInt32) : Bool :=
  a.write && r.write && !a.atomic && !r.atomic &&
    let m := r.mask &&& mask
    let d := snap ^^^ r.snap
    (m &&& 1 == 0 || d &&& (0xFF : UInt32) == 0) &&
    (m &&& 2 == 0 || d &&& (0xFF00 : UInt32) == 0) &&
    (m &&& 4 == 0 || d &&& (0xFF0000 : UInt32) == 0) &&
    (m &&& 8 == 0 || d &&& (0xFF000000 : UInt32) == 0)

def flagSet (C : Cfg) (r : Rec) (a : Access) : Option Bool :=
  if !a.write && !a.atomic then
    if C.unsure.contains a.line then none else some (C.flags.get? a.line == some r.line && r.write)
  else if C.unsure.contains r.line then none
  else some (a.write && !r.write && !r.atomic && C.flags.get? r.line == some a.line)

def St.deferWW (S : St) (k : UInt64) (info : Info) (definite : Bool) : St :=
  let (S, i) := match S.wwAt.get? k with
    | some i => (S, i)
    | none => ({ S with ww := S.ww.push { key := k, epoch := S.epoch }, wwAt := S.wwAt.insert k S.ww.size }, S.ww.size)
  let p := S.ww[i]!
  match p.lines.findIdx? (·.1.line == info.line) with
  | some j => if p.lines[j]!.2 || !definite then S else { S with ww := S.ww.set! i { p with lines := p.lines.set! j (info, definite) } }
  | none => { S with ww := S.ww.set! i { p with lines := p.lines.push (info, definite) } }

def conflict (C : Cfg) (S : St) (space alloc w : Nat) (r : Rec) (a : Access) (mask : UInt8)
    (snap : UInt32) (full : Bool := false) : Except String (St × Option Out) := do
  let tierT := a.taint || r.taint
  let k := key alloc w
  let info (t : Tmpl) : Info :=
    { tmpl := t, line := a.line, wit := a.wit, other := r.wit, write := a.write, atomic := a.atomic,
      rwrite := r.write, ratomic := r.atomic, rline := r.line,
      alloc := (a.view.map (·.1)).getD alloc, wordOff := w * 4 - (a.view.map (·.2)).getD 0 }
  let hb := if C.usesAtomics then S.hbLevel space r a.th else none
  if r.tg == S.tg then
    let S := if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert k } else S
    if r.epoch != S.epoch then
      let isIb := C.ibAllocs.contains alloc
      let mep := if isIb then S.mep8 else if space == 3 then S.mep3 else if space == 1 then S.mep1 else 0
      if (C.strict || isIb) && r.mep == mep && hb != some 0 then return (S, some { info := info .memflags, definite := false })
      return (S, none)
    let ww := a.write && r.write && !a.atomic && !r.atomic
    match hb with
    | some 0 => return (S, none)
    | some _ =>
      if ww then return (S.deferWW k { info .tgHb with write := true, atomic := false } false, none)
      return (S, some { info := info .tgHb, definite := false })
    | none => pure ()
    if sameValue r mask a snap then
      return (S, some { info := { info .tgSame with aread := S.aread, full }, definite := false })
    if r.th / 32 == a.th / 32 then
      let ph := S.phase.getD (a.th / 32) 0
      if r.phase != ph && sgOrdered (S.fired.getD (a.th / 32) #[]) ph r.phase ph (r.th % 32) (a.th % 32) then
        return (S, none)
      if ww then return (S.deferWW k { info .tgSg with write := true, atomic := false } false, none)
      return (S, some { info := info .tgSg, definite := false })
    match flagSet C r a with
    | none => throw s!"a test-and-set at line {a.line} this module cannot compare"
    | some true => return (S, some { info := info .tgFlag, definite := false })
    | some false => pure ()
    let note := S.syncTaintTg && !tierT
    let i := { info .tg with syncNote := note }
    if ww then return (S.deferWW k { i with write := true, atomic := false } !(tierT || note), none)
    return (S, some { info := i, definite := !(tierT || note), deferrable := a.plain })
  else
    match hb with
    | some 0 => return (S, none)
    | some _ => return (S, some { info := info .devHb, definite := false })
    | none => pure ()
    if sameValue r mask a snap then
      return (S, some { info := { info .devSame with aread := S.aread, full }, definite := false })
    match flagSet C r a with
    | none => throw s!"a test-and-set at line {a.line} this module cannot compare"
    | some true => return (S, some { info := info .devFlag, definite := false })
    | some false => pure ()
    let note := S.syncTaintDev && !tierT
    let relaxed := S.rf.contains (S.tg, a.th) || S.rf.contains (r.tg, r.th)
    return (S, some { info := { info .dev with syncNote := note, relaxed },
                      definite := !(tierT || note), deferrable := a.plain })

def atomicExempt (aScope aOff aSize rScope rOff rSize : Nat) (sameTg : Bool) : Bool :=
  aOff == rOff && aSize == rSize &&
    (if sameTg then decide (1 ≤ aScope) && decide (1 ≤ rScope) else decide (2 ≤ aScope) && decide (2 ≤ rScope))

def recStep (C : Cfg) (space alloc w : Nat) (mask : UInt8) (a : Access) (snap : UInt32)
    (full : Bool) (S : St) (outs : Array Out) (mine : Option Nat) (i : Nat) (r : Rec) :
    Except String (St × Array Out × Option Nat) := do
  if r.tg == S.tg && r.th == a.th then
    return (S, outs, if r.write == a.write && r.atomic == a.atomic &&
        (!a.atomic || (r.off == a.off && r.size == a.size && r.scope == a.scope)) then some i else mine)
  if r.mask &&& mask == 0 || !(a.write || r.write) ||
      (a.atomic && r.atomic && atomicExempt a.scope a.off a.size r.scope r.off r.size (r.tg == S.tg)) then
    return (S, outs, mine)
  let (S', o) ← conflict C S space alloc w r a mask snap full
  return (S', match o with | some o => outs.push o | none => outs, mine)

def recWordMany (C : Cfg) (space alloc w : Nat) (mask : UInt8) (a : Access) (snap : UInt32)
    (full : Bool) (rs : Array Rec) (i : Nat) (S : St) (outs : Array Out) (mine : Option Nat) :
    Except String (St × Array Out × Option Nat) :=
  if h : i < rs.size then do
    let (S', outs', mine') ← recStep C space alloc w mask a snap full S outs mine i rs[i]
    recWordMany C space alloc w mask a snap full rs (i + 1) S' outs' mine'
  else pure (S, outs, mine)
termination_by rs.size - i

def recWord (C : Cfg) (S : St) (space alloc w : Nat) (ent : WordSlot) (mask : UInt8)
    (a : Access) (snap : UInt32) (outs : Array Out) : Except String (St × WordSlot × Array Out) := do
  let ph := S.phase.getD (a.th / 32) 0
  let isIb := C.ibAllocs.contains alloc
  let mep := if isIb then S.mep8 else if space == 3 then S.mep3 else if space == 1 then S.mep1 else 0
  let clk := match S.hb[a.th]? with | some h => h.clk | none => 0
  let fresh : Rec := { tg := S.tg, th := a.th, wit := a.wit, epoch := S.epoch, mask, write := a.write,
                       atomic := a.atomic, line := a.line, taint := a.taint, phase := ph, snap, mep,
                       clk, off := a.off, size := a.size, scope := a.scope, isIb }
  let finish (S : St) (outs : Array Out) (mine : Option Nat) : Except String (St × WordSlot × Array Out) :=
    let ent := match mine with
      | some i =>
        let m := ent.get! i
        let old := m.mask &&& ~~~mask
        if old == 0 || (m.epoch == S.epoch && m.clk == clk && m.phase == ph) then
          let (mask', snap') := if m.epoch == S.epoch then
              let snap' := if a.write && old != 0 then
                  (if old &&& 1 != 0 then m.snap &&& 0xFF else snap &&& 0xFF) |||
                  (if old &&& 2 != 0 then m.snap &&& 0xFF00 else snap &&& 0xFF00) |||
                  (if old &&& 4 != 0 then m.snap &&& 0xFF0000 else snap &&& 0xFF0000) |||
                  (if old &&& 8 != 0 then m.snap &&& 0xFF000000 else snap &&& 0xFF000000)
                else snap
              (m.mask ||| mask, snap')
            else (mask, snap)
          ent.set! i { m with epoch := S.epoch, mask := mask', line := a.line, taint := a.taint || m.taint,
                              phase := ph, snap := snap', mep, clk }
        else if ent.size < C.maxRecs then ent.push fresh else ent
      | none => if ent.size < C.maxRecs then ent.push fresh else ent
    pure (S, ent, outs)
  let full := ent.size ≥ C.maxRecs
  match ent with
  | .empty => return (S, .one fresh, outs)
  | .one r0 => let (S, outs, mine) ← recStep C space alloc w mask a snap full S outs none 0 r0; finish S outs mine
  | .two r0 r1 =>
    let (S, outs, mine) ← recStep C space alloc w mask a snap full S outs none 0 r0
    let (S, outs, mine) ← recStep C space alloc w mask a snap full S outs mine 1 r1
    finish S outs mine
  | .many rs =>
    let (S, outs, mine) ← recWordMany C space alloc w mask a snap full rs 0 S outs none
    finish S outs mine

def accessLoop (C : Cfg) (a : Access) (space alloc off n : Nat) (snapOf : Nat → UInt32)
    (w hiW : Nat) (tbl : Std.HashMap UInt64 WordSlot) (S : St) (outs : Array Out) :
    Except String (Std.HashMap UInt64 WordSlot × St × Array Out) :=
  if w < hiW then do
    let (lo, hi) := (max off (w * 4), min (off + n) (w * 4 + 4))
    let mask : UInt8 := ((1 <<< (hi - lo).toUInt8) - 1) <<< (lo - w * 4).toUInt8
    let k := key alloc w
    let (S', ent, outs') ← recWord C S space alloc w ((tbl.get? k).getD .empty) mask a (if a.write then snapOf w else 0) outs
    accessLoop C a space alloc off n snapOf (w + 1) hiW ((tbl.erase k).insert k ent) S' outs'
  else pure (tbl, S, outs)
termination_by hiW - w

def access (C : Cfg) (S : St) (a : Access) (space alloc off n : Nat) (snapOf : Nat → UInt32) :
    Except String (St × Array Out) :=
  if n == 0 then pure (S, #[])
  else do
    let isTg := space == 3
    let tbl := if isTg then S.tgm else S.dev
    let S := if isTg then { S with tgm := {} } else { S with dev := {} }
    let (tbl, S, outs) ← accessLoop C a space alloc off n snapOf (off / 4) ((off + n - 1) / 4 + 1) tbl S #[]
    return (if isTg then { S with tgm := tbl } else { S with dev := tbl }, outs)

def St.flushWW (C : Cfg) (S : St) : Except String (St × Array Out) := do
  let mut outs := #[]
  for p in S.ww do
    let ent := ((S.tgm.get? p.key <|> S.dev.get? p.key)).getD .empty
    let (_, n, same) := ent.foldl (init := (#[none, none, none, none], 0, true)) fun (last, n, same) r =>
      if r.write && !r.atomic && r.epoch == p.epoch && r.tg == S.tg then Id.run do
        let mut (last, same) : Array (Option UInt32) × Bool := (last, same)
        for i in [0:4] do
          if bit r.mask i then match last[i]! with
            | some x => if x != byte r.snap i then same := false
            | none => last := last.set! i (some (byte r.snap i))
        return (last, n + 1, same)
      else (last, n, same)
    let suffix? : Option Suffix :=
      if !(same && n > 1) then none
      else some (if ent.size ≥ C.maxRecs then .wwFull else if S.aread then .wwAread else .wwBenign)
    for (info, definite) in p.lines do
      outs := outs.push (match suffix? with
        | some suf => { info := { info with suffix := suf }, definite := false }
        | none => { info, definite })
  return ({ S with ww := #[], wwAt := {} }, outs)

/-! ## Static module queries -/

private def isKnownPrefix (n : String) : Bool := n.startsWith "air." || n.startsWith "llvm."

private def isAtomicSyncPrefix (n : String) : Bool :=
  ["air.atomic.", "air.load.system_coherent", "air.store.system_coherent",
   "air.load.device_coherent", "air.store.device_coherent"].any (n.startsWith ·)

def hasOrdering (i : Instr) : Bool := match i.op with
  | .fence _ => true
  | .atomicrmw _ _ _ o => o != .monotonic && o != .unordered
  | .cmpxchg _ _ _ s f _ => (s != .monotonic && s != .unordered) || (f != .monotonic && f != .unordered)
  | .call n _ args _ =>
    if !isKnownPrefix n || n.startsWith "air.atomic.fence" then true
    else if n.startsWith "air.atomic." then
      match (n.drop 11).toString.splitOn "." with
      | sp :: k :: _ =>
        let isZero (i : Nat) : Bool := (args[i]? : Option Value) matches some (.int _ 0)
        if !(sp == "global" || sp == "local" || sp == "generic") then true
        else if k == "load" then !isZero 1
        else if k == "cmpxchg" then !(isZero 3 && isZero 4)
        else if ["store", "xchg", "add", "sub", "and", "or", "xor", "min", "max"].contains k then !isZero 2
        else true
      | _ => true
    else false
  | _ => false

def maySync (i : Instr) : Bool := match i.op with
  | .fence _ | .atomicrmw .. | .cmpxchg .. => true
  | .call n .. => !isKnownPrefix n || n.startsWith "air.wg.barrier" || isAtomicSyncPrefix n
  | _ => false

def maySyncBarOnly (i : Instr) : Bool := match i.op with
  | .call n .. => n.startsWith "air.wg.barrier" | _ => false

def usesAtomics (m : Module) : Bool :=
  m.functions.any fun f =>
    if f.isDecl then !isKnownPrefix f.name || isAtomicSyncPrefix f.name
    else f.blocks.any fun b => b.instrs.any fun i => match i.op with
      | .atomicrmw .. | .cmpxchg .. | .fence _ => true
      | .call n .. => !isKnownPrefix n && (m.function? n).all (·.isDecl)
      | _ => false

def opLocals (phi : Bool := true) : Op → List String
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .store a b _ | .extractelement a b
  | .shufflevector a b _ | .insertvalue a b _ | .atomicrmw _ a b _ => locs [a, b]
  | .fneg a | .freeze a | .cast _ a _ | .load _ a _ | .condbr a _ _ | .switch a _ _
  | .extractvalue a _ => locs [a]
  | .select a b c | .insertelement a b c | .cmpxchg a b c _ _ _ => locs [a, b, c]
  | .phi inc => if phi then locs (inc.map (·.1)) else []
  | .gep _ b idx => locs (b :: idx)
  | .alloca _ c _ => locs c.toList
  | .call _ _ args _ => locs args
  | .ret v => locs v.toList
  | _ => []
where
  locs (vs : List Value) : List String := vs.filterMap fun | .local n _ => some n | _ => none

def atomicLoad (n : String) : Bool :=
  n.startsWith "air.load.system_coherent" || n.startsWith "air.load.device_coherent" ||
    (n.startsWith "air.atomic." && match (n.drop 11).toString.splitOn "." with
      | w :: l :: _ => !w.isEmpty && w.all (fun ch => ch.isAlphanum || ch == '_') && l.startsWith "load"
      | _ => false)

def isPoll (b : Block) : Bool :=
  match (b.instrs.back?.map (·.op) : Option Op) with
  | some (.condbr c tl fl) =>
    if !(tl == b.label || fl == b.label) then false
    else if b.instrs.any (fun i => maySync i && !(match i.op with | .call n .. => atomicLoad n | _ => false)) then false
    else
      let loads := b.instrs.filterMap fun i => if maySync i then i.res else none
      let defs (n : String) := b.instrs.find? (·.res == some n)
      let rec go (fuel : Nat) (work seen : List String) : Bool := match fuel, work with
        | 0, _ | _, [] => false
        | f + 1, v :: rest =>
          if seen.contains v then go f rest seen
          else match defs v with
            | none => go f rest seen
            | some i => loads.contains v || go f (opLocals false i.op ++ rest) (v :: seen)
      go (b.instrs.size * 8 + 8) (match c with | .local n _ => [n] | _ => []) []
  | _ => false

def ctlSync (m : Module) (mp : Monitor.MProg) : Array (Array Bool) :=
  let fs := (m.functions.filter (!·.isDecl)).toArray
  let syncInstr := if fs.any fun f => f.blocks.any fun b => b.instrs.any hasOrdering then maySync else maySyncBarOnly
  (fs.zip mp.fns).map fun (f, mf?) => match mf? with
    | none => #[]
    | some mf =>
      let sync := f.blocks.map fun b => b.instrs.any syncInstr
      (List.range f.blocks.size).toArray.map fun bi =>
        (mf.info.graph[bi]?.getD #[]).size ≥ 2 &&
          let inR := ((mf.info.regions[bi]?).map (·.1)).getD #[]
          let region := (List.range inR.size).filter (inR[·]!)
          region.any (sync.getD · false) && !(region == [bi] && isPoll f.blocks[bi]!)

def flagReads (m : Module) : Std.HashMap Nat Nat × Std.HashSet Nat := Id.run do
  let mut (out, unsure) : Std.HashMap Nat Nat × Std.HashSet Nat := ({}, {})
  for f in m.functions do
    let mut uses : Std.HashMap String Nat := {}
    for b in f.blocks do
      for i in b.instrs do
        for n in opLocals true i.op do uses := uses.insert n (uses.getD n 0 + 1)
    for b in f.blocks do
      let some t := b.instrs.back? | continue
      let .condbr (.local cn _) tl fl := t.op | continue
      if uses.get? cn != some 1 then continue
      let defs (n : String) : Option Instr := b.instrs.find? (·.res == some n)
      let some c := defs cn | continue
      let .icmp p ca cb := c.op | continue
      if !(p == .eq || p == .ne) then continue
      let some ld := ([ca, cb].findSome? fun | .local n _ => some n | _ => none).bind defs | continue
      let .load (.int bits) ptr al := ld.op | continue
      let some lres := ld.res | continue
      if ld.flags.contains "volatile" || uses.get? lres != some 1 then continue
      if !([ca, cb].any fun v => v matches .int ..) || bits > 32 || al.getD 0 * 8 < bits then continue
      for (side, other) in [(tl, fl), (fl, tl)] do
        let some sb := f.blocks.find? (·.label == side) | continue
        if sb.instrs.size != 2 then continue
        let st := sb.instrs[0]!
        let .br tgt := sb.instrs[1]!.op | continue
        if tgt != other then continue
        let pv : Option (Value × Value) := match st.op with
          | .call n _ (p :: v :: _) _ =>
            (["air.atomic.global.store.i", "air.atomic.local.store.i"].find? (n.startsWith ·)).bind fun s =>
              if ["8", "16", "32"].contains (n.drop s.length).toString then some (p, v) else none
          | .store v p _ => if st.flags.contains "volatile" then none else some (p, v)
          | _ => none
        let some (sp, sv) := pv | continue
        if !(match sv with | .int (.int w) _ => w == bits | _ => false) then continue
        match sp, ptr with
        | .local a _, .local b _ | .global a _, .global b _ => if a == b then out := out.insert ld.line st.line
        | .local .., .global .. | .global .., .local .. => pure ()
        | _, _ => unsure := unsure.insert ld.line
  return (out, unsure)

end AIRLean.Sem.RaceDet
