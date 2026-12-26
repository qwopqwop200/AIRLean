import Std.Data.HashMap
import AIRLean.IR.Syntax

/-!
# Runtime definitions for loop-carried integer reduction accumulator bounds (`Overflow/AccumBoundsDefs`)
-/

namespace AIRLean.Overflow
open AIRLean.IR

def i32Min : Int := -(2 ^ 31)
def i32Max : Int := 2 ^ 31 - 1

/-- Canonical per-iteration reduction step kinds for integer accumulators. -/
inductive AccumStepKind where
  | i8MulI8 | u8MulU8 | i8MulU8 | i16MulI16 | i32Sum | bounded (maxStep : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

def AccumStepKind.stepRange : AccumStepKind → Int × Int
  | .i8MulI8 => (-16256, 16384) | .u8MulU8 => (0, 65025) | .i8MulU8 => (-32640, 32385)
  | .i16MulI16 => (-1073709056, 1073741824) | .i32Sum => (-(2 ^ 31), 2 ^ 31 - 1)
  | .bounded m => (-(m : Int), (m : Int))

def AccumStepKind.maxStep : AccumStepKind → Nat
  | .i8MulI8 => 16384 | .u8MulU8 => 65025 | .i8MulU8 => 32640
  | .i16MulI16 => 1073741824 | .i32Sum => 2 ^ 31 | .bounded m => m

def AccumStepKind.label : AccumStepKind → String
  | .i8MulI8 => "i8*i8->i32" | .u8MulU8 => "u8*u8->i32" | .i8MulU8 => "i8*u8->i32"
  | .i16MulI16 => "i16*i16->i32" | .i32Sum => "i32->i32" | .bounded m => s!"bounded({m})->i32"

structure IntAccumSpec where
  initVal : Int := 0
  tripCount : Nat
  maxStep : Nat
  stepLo : Int := -(maxStep : Int)
  stepHi : Int := (maxStep : Int)
  deriving Repr, Inhabited, BEq

def IntAccumSpec.ofKind (kind : AccumStepKind) (tripCount : Nat) (initVal : Int := 0) : IntAccumSpec :=
  let (lo, hi) := kind.stepRange
  { initVal, tripCount, maxStep := kind.maxStep, stepLo := lo, stepHi := hi }

def IntAccumSpec.negateStep (s : IntAccumSpec) : IntAccumSpec :=
  { s with stepLo := -s.stepHi, stepHi := -s.stepLo }

def accumRun (initVal : Int) (steps : Nat → Int) : Nat → Int
  | 0 => initVal | k + 1 => accumRun initVal steps k + steps k

def accumRunSub (initVal : Int) (steps : Nat → Int) : Nat → Int
  | 0 => initVal | k + 1 => accumRunSub initVal steps k - steps k

def accumBound (s : IntAccumSpec) : Nat := s.initVal.natAbs + s.tripCount * s.maxStep
def accumSafeSigned32B (s : IntAccumSpec) : Bool := decide (accumBound s ≤ 2 ^ 31 - 1)

private def endVals (s : IntAccumSpec) : Int × Int :=
  (s.initVal + (s.tripCount : Int) * s.stepHi, s.initVal + (s.tripCount : Int) * s.stepLo)

def accumExceedsSigned32B (s : IntAccumSpec) : Bool :=
  let (hi, lo) := endVals s
  decide (hi > i32Max ∨ hi < i32Min ∨ lo < i32Min ∨ lo > i32Max)

def accumWitness (s : IntAccumSpec) : Option (Int × Int) :=
  let (hi, lo) := endVals s
  if hi > i32Max || hi < i32Min then some (s.stepHi, hi)
  else if lo < i32Min || lo > i32Max then some (s.stepLo, lo) else none

inductive AccumVerdict where
  | safe | suspect (reason : String) | unknown
  deriving Repr, Inhabited, BEq, DecidableEq

def classifyAccum (s : IntAccumSpec) : AccumVerdict :=
  if accumSafeSigned32B s then .safe
  else if accumExceedsSigned32B s then .suspect "loop-carried i32 reduction accumulator may overflow"
  else .unknown

/-! ### Bounded-fuel AIR IR loop-carried reduction accumulator detector -/

private def accumValTy : Value → Ty
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t | .agg t _ | .cexpr t _ => t
  | .md _ => .metadata

private def accumIntBits (m : Module) : Ty → Option Nat
  | .int b => some b | t => match m.resolve t with | .int b => some b | _ => none

private def narrowExtInfo (m : Module) (defs : Std.HashMap String Instr) :
    Nat → Value → Option (Nat × Bool)
  | 0, _ => none
  | fuel + 1, .local name _ =>
    (defs.get? name).bind fun ins => match ins.op with
      | .cast .sext a _ => (accumIntBits m (accumValTy a)).map (·, true)
      | .cast .zext a _ => (accumIntBits m (accumValTy a)).map (·, false)
      | .freeze a => narrowExtInfo m defs fuel a
      | _ => none
  | _, _ => none

def classifyAccumStep (m : Module) (defs : Std.HashMap String Instr) : Nat → Value → AccumStepKind
  | 0, _ => .i32Sum
  | _, .int _ c => .bounded c.natAbs
  | fuel + 1, .local name _ =>
    match defs.get? name with
    | none => .i32Sum
    | some ins =>
      match ins.op with
      | .bin .mul a b =>
        match narrowExtInfo m defs 4 a, narrowExtInfo m defs 4 b with
        | some (8, true), some (8, true) => .i8MulI8
        | some (8, false), some (8, false) => .u8MulU8
        | some (8, true), some (8, false) | some (8, false), some (8, true) => .i8MulU8
        | some (16, true), some (16, true) => .i16MulI16
        | _, _ => .i32Sum
      | .cast .sext a _ => match accumIntBits m (accumValTy a) with
        | some 8 => .bounded 128 | some 16 => .bounded 32768 | _ => .i32Sum
      | .cast .zext a _ => match accumIntBits m (accumValTy a) with
        | some 8 => .bounded 255 | some 16 => .bounded 65535 | _ => .i32Sum
      | .freeze a => classifyAccumStep m defs fuel a
      | _ => .i32Sum
  | _, _ => .i32Sum

structure DetectedAccum where
  phi : String
  line : Nat
  kind : AccumStepKind
  spec : IntAccumSpec
  verdict : AccumVerdict
  deriving Repr, Inhabited

private def latchTripCount (defs : Std.HashMap String Instr) (hdrLabel : String)
    (latch : Block) (ivs : Std.HashMap String (Int × String × Int)) : Option Nat := do
  let .condbr (.local condName _) tLbl fLbl := (← latch.instrs.back?).op | none
  let contT := tLbl == hdrLabel
  if contT == (fLbl == hdrLabel) then none
  let .icmp pred lhs rhs := (← defs.get? condName).op | none
  let flip : ICmp → ICmp
    | .eq => .ne | .ne => .eq | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle
    | .ult => .uge | .uge => .ult | .ule => .ugt | .ugt => .ule
  let swap : ICmp → ICmp
    | .eq => .eq | .ne => .ne | .slt => .sgt | .sgt => .slt | .sle => .sge | .sge => .sle
    | .ult => .ugt | .ugt => .ult | .ule => .uge | .uge => .ule
  let cp := if contT then pred else flip pred
  let (vn, bound, p) ← match lhs, rhs with
    | .local v _, .int _ k => some (v, k, cp) | .int _ k, .local v _ => some (v, k, swap cp) | _, _ => none
  for (phiName, (initV, nextName, stepV)) in ivs.toList do
    if stepV == 1 && initV ≥ 0 && (vn == nextName || vn == phiName) then
      match p with
      | .slt | .ult | .ne => if bound > initV then return (bound - initV).toNat
      | .sle | .ule => if bound ≥ initV then return (bound - initV + 1).toNat
      | _ => pure ()
  none

private def termSuccs (i : Instr) : List String :=
  match i.op with | .br l => [l] | .condbr _ t f => [t, f] | .switch _ d cs => d :: cs.map (·.2) | _ => []

private def addSubMatch (op : Op) (pname : String) : Option (Value × Bool) :=
  match op with
  | .bin .add (.local an _) b => if an == pname then some (b, false) else
      match b with | .local bn _ => if bn == pname then some (.local an .void, false) else none | _ => none
  | .bin .add a (.local bn _) => if bn == pname then some (a, false) else none
  | .bin .sub (.local an _) b => if an == pname then some (b, true) else none
  | _ => none

def detectIntAccums (m : Module) (f : Function) : Array DetectedAccum := Id.run do
  let n := f.blocks.size
  if n == 0 then return #[]
  let mut defs : Std.HashMap String Instr := {}
  let mut labels : Std.HashMap String Nat := {}
  for h : bi in [0:n] do
    let b := f.blocks[bi]; labels := labels.insert b.label bi
    for i in b.instrs do if let some r := i.res then defs := defs.insert r i
  let succ : Array (List Nat) := f.blocks.map fun b =>
    ((b.instrs.back?.map termSuccs).getD []).filterMap labels.get?
  let mut out : Array DetectedAccum := #[]
  for h : hb in [0:n] do
    let hdr := f.blocks[hb]
    let mut fwd := (Array.replicate n false).set! hb true; let mut work := [hb]
    for _ in [0:n + 1] do
      match work with
      | [] => break
      | x :: rest =>
        work := rest
        for y in succ[x]! do if !fwd[y]! then fwd := fwd.set! y true; work := y :: work
    let isBack (lbl : String) := (labels.get? lbl).any (fwd[·]!)
    let mut ivs : Std.HashMap String (Int × String × Int) := {}
    for i in hdr.instrs do
      let (.phi inc, some pname) := (i.op, i.res) | continue
      let (back, entry) := inc.partition fun (_, lbl) => isBack lbl
      if back.length == 1 && entry.length == 1 then
        if let ((.int _ initV, _), (.local nextName _, _)) := (entry.head!, back.head!) then
          if let some ni := defs.get? nextName then
            match ni.op with
            | .bin .add (.local a _) (.int _ s) | .bin .add (.int _ s) (.local a _) =>
              if a == pname then ivs := ivs.insert pname (initV, nextName, s)
            | _ => pure ()
    for i in hdr.instrs do
      let (.phi inc, some pname) := (i.op, i.res) | continue
      if ivs.contains pname || accumIntBits m i.ty != some 32 then continue
      let (back, entry) := inc.partition fun (_, lbl) => isBack lbl
      if back.length != 1 || entry.length != 1 then continue
      let initC? := match entry.head!.1 with
        | .int _ c => let r := c % (2 ^ 32); some (if r ≥ 2 ^ 31 then r - 2 ^ 32 else r)
        | .zero _ => some 0 | _ => none
      let (some initC, (backVal, backLbl)) := (initC?, back.head!) | continue
      let some backBi := labels.get? backLbl | continue
      let some trip := latchTripCount defs hdr.label f.blocks[backBi]! ivs | continue
      let .local nextName _ := backVal | continue
      let some nextIns := defs.get? nextName | continue
      let some (stepVal, isSub) := addSubMatch nextIns.op pname | continue
      if stepVal matches .int _ _ then continue
      let kind := classifyAccumStep m defs 6 stepVal
      let spec := let b := IntAccumSpec.ofKind kind trip initC; if isSub then b.negateStep else b
      out := out.push { phi := pname, line := i.line, kind, spec, verdict := classifyAccum spec }
  return out

end AIRLean.Overflow
