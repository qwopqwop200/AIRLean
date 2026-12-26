import AIRLean.Overflow.Model
import AIRLean.Overflow.KnownBitsDefs

/-!
# Interval invariants and overflow checker runtime definitions (`Overflow/CheckDefs`)

Executable abstract domain (`Itv`, `AV`, `AS`), transfer functions (`mulI`, `rav`, `aav`,
`refine`, `xfer`), and inductive-invariant / clean-register checkers (`checkProg`, `cleanOK`,
`accClean`) decoupled from the soundness proofs in `AIRLean.Overflow.Check` and
`AIRLean.Overflow.KnownBits`.
-/

namespace AIRLean.Overflow

structure Itv where
  lo : Int
  hi : Int
  deriving Repr, Inhabited, BEq

abbrev AV := Option Itv

abbrev AS := Array AV

def AS.get (A : AS) (i : Nat) : AV := A[i]?.getD none
def AS.put (A : AS) (i : Nat) (v : AV) : AS := A.setIfInBounds i v

def Opnd.av (A : AS) : Opnd → AV
  | .r i => A.get i
  | .k v => some ⟨v, v⟩

/-! ### Interval operations -/

def mulI (a b : Itv) : AV :=
  if 0 ≤ a.lo ∧ 0 ≤ b.lo then some ⟨a.lo * b.lo, a.hi * b.hi⟩
  else if a.lo = a.hi ∧ 0 ≤ a.lo then some ⟨a.lo * b.lo, a.lo * b.hi⟩
  else if b.lo = b.hi ∧ 0 ≤ b.lo then some ⟨a.lo * b.lo, a.hi * b.lo⟩
  else none

def rav : ROp → AV → AV → AV
  | .add, some a, some b => some ⟨a.lo + b.lo, a.hi + b.hi⟩
  | .sub, some a, some b => some ⟨a.lo - b.hi, a.hi - b.lo⟩
  | .mul, some a, some b => mulI a b
  | _, _, _ => none

def AV.join : AV → AV → AV
  | some a, some b => some ⟨min a.lo b.lo, max a.hi b.hi⟩
  | _, _ => none

/-- Unsigned range of `w` bits. -/
def urange (w : Nat) : AV := some ⟨0, pw w - 1⟩
/-- Signed range of `w` bits (`w ≥ 1`). -/
def srange (w : Nat) : AV := if 0 < w then some ⟨-pw (w - 1), pw (w - 1) - 1⟩ else none

def fitsU (w : Nat) : AV → Bool
  | some I => decide (0 ≤ I.lo) && decide (I.hi < pw w)
  | none => false

def fitsS (w : Nat) : AV → Bool
  | some I => decide (0 < w) && decide (-pw (w - 1) ≤ I.lo) && decide (I.hi < pw (w - 1))
  | none => false

/-! ### Operations that read numbers -/

def abase (op : AOp) (w : Nat) : AV := if op.signedRes then srange w else urange w

/-- Lift an unsigned-fitting interval `AV` to `KnownBits w` (`V44b`/`V45`). -/
def avToKB (w : Nat) : AV → AIRLean.KnownBits w
  | some I =>
    if 0 ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi < pw w then
      AIRLean.KnownBits.ofRange w I.lo.toNat I.hi.toNat
    else AIRLean.KnownBits.top w
  | none => AIRLean.KnownBits.top w

/-- Project `KnownBits w` back to a sound unsigned interval `[uMin, uMax]`. -/
def kbToAV {w : Nat} (kb : AIRLean.KnownBits w) : AV :=
  some ⟨Int.ofNat kb.uMin, Int.ofNat kb.uMax⟩

def aav (op : AOp) (w : Nat) (a b : AV) : AV :=
  match op, a, b with
  | .urem, _, some J =>
    if J.lo = J.hi ∧ 0 < J.lo ∧ J.lo < pw w then some ⟨0, J.lo - 1⟩ else abase .urem w
  | .udiv, some I, some J =>
    if J.lo = J.hi ∧ 0 < J.lo ∧ J.lo < pw w ∧ fitsU w (some I) = true
    then some ⟨I.lo / J.lo, I.hi / J.lo⟩ else abase .udiv w
  | .and, a, b => kbToAV (AIRLean.KnownBits.and (avToKB w a) (avToKB w b))
  | .or, a, b => kbToAV (AIRLean.KnownBits.or (avToKB w a) (avToKB w b))
  | .xor, a, b => kbToAV (AIRLean.KnownBits.xor (avToKB w a) (avToKB w b))
  | .lshr, a, some J =>
    if J.lo = J.hi ∧ 0 ≤ J.lo ∧ J.lo < (w : Int)
    then kbToAV (AIRLean.KnownBits.lshr (avToKB w a) J.lo.toNat)
    else abase .lshr w
  | .umin, some I, some J =>
    if fitsU w (some I) = true ∧ fitsU w (some J) = true
    then some ⟨min I.lo J.lo, min I.hi J.hi⟩ else abase .umin w
  | .umax, some I, some J =>
    if fitsU w (some I) = true ∧ fitsU w (some J) = true
    then some ⟨max I.lo J.lo, max I.hi J.hi⟩ else abase .umax w
  | .smin, some I, some J =>
    if fitsS w (some I) = true ∧ fitsS w (some J) = true
    then some ⟨min I.lo J.lo, min I.hi J.hi⟩ else abase .smin w
  | .smax, some I, some J =>
    if fitsS w (some I) = true ∧ fitsS w (some J) = true
    then some ⟨max I.lo J.lo, max I.hi J.hi⟩ else abase .smax w
  | .shl, some I, some J =>
    if 0 ≤ I.lo ∧ 0 ≤ J.lo ∧ J.hi < (w : Int) ∧ I.hi < pw w ∧
       I.hi * pw J.hi.toNat < pw w
    then some ⟨I.lo * pw J.lo.toNat, I.hi * pw J.hi.toNat⟩ else abase .shl w
  | op, _, _ => abase op w

/-! ### Conditions -/

def Pred.neg : Pred → Pred
  | .eq => .ne | .ne => .eq | .ult => .uge | .uge => .ult | .ule => .ugt | .ugt => .ule
  | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle

/-- What `x p y` says about intervals of `x` and `y`. -/
def box (p : Pred) (I J : Itv) : Itv × Itv :=
  match p with
  | .eq => (⟨max I.lo J.lo, min I.hi J.hi⟩, ⟨max I.lo J.lo, min I.hi J.hi⟩)
  | .ne =>
    if J.lo = J.hi then
      (⟨if I.lo = J.lo then I.lo + 1 else I.lo, if I.hi = J.lo then I.hi - 1 else I.hi⟩, J)
    else (I, J)
  | .ult | .slt => (⟨I.lo, min I.hi (J.hi - 1)⟩, ⟨max J.lo (I.lo + 1), J.hi⟩)
  | .ule | .sle => (⟨I.lo, min I.hi J.hi⟩, ⟨max J.lo I.lo, J.hi⟩)
  | .ugt | .sgt => (⟨max I.lo (J.lo + 1), I.hi⟩, ⟨J.lo, min J.hi (I.hi - 1)⟩)
  | .uge | .sge => (⟨max I.lo J.lo, I.hi⟩, ⟨J.lo, min J.hi I.hi⟩)

/-- Narrow `a` to `I`; `none` when that is empty or contradicts a constant. -/
def upd (A : AS) (a : Opnd) (I : Itv) : Option AS :=
  if I.hi < I.lo then none
  else match a with
    | .r i => some (A.put i (some I))
    | .k v => if I.lo ≤ v ∧ v ≤ I.hi then some A else none

def fitsP (p : Pred) (w : Nat) (X : AV) : Bool := if p.signed then fitsS w X else fitsU w X

def refineCmp (A : AS) (p : Pred) (w : Nat) (a b : Opnd) : Option AS :=
  match a.av A, b.av A with
  | some I, some J =>
    if fitsP p w (some I) && fitsP p w (some J) then
      let r := box p I J
      (upd A a r.1).bind fun A1 => upd A1 b r.2
    else some A
  | _, _ => some A

/-- What holds when `c` evaluates to `pos`; `none` when it cannot. -/
def refine (A : AS) : Cond → Bool → Option AS
  | .cmp p w a b, pos => refineCmp A (if pos then p else p.neg) w a b
  | .and c d, true => (refine A c true).bind fun A1 => refine A1 d true
  | .and _ _, false => some A
  | .or c d, false => (refine A c false).bind fun A1 => refine A1 d false
  | .or _ _, true => some A
  | .not c, pos => refine A c !pos
  | .lit b, pos => if b == pos then some A else none
  | .rng a lo hi, true => match a.av A with
    | some I => upd A a ⟨max I.lo lo, min I.hi hi⟩
    | none => upd A a ⟨lo, hi⟩
  | .rng _ _ _, false => some A

/-! ### Instructions, blocks, edges -/

def xfer (A : AS) : Ins → AS
  | .ring op d a b => A.put d (rav op (a.av A) (b.av A))
  | .sext d w a => A.put d (if fitsS w (a.av A) then a.av A else srange w)
  | .zext d w a => A.put d (if fitsU w (a.av A) then a.av A else urange w)
  | .anch op d w a b => A.put d (aav op w (a.av A) (b.av A))
  | .copy d a => A.put d (a.av A)
  | .setc d _ => A.put d (some ⟨0, 1⟩)
  | .select d _ a b => A.put d (AV.join (a.av A) (b.av A))
  | .havoc d lo hi => A.put d (some ⟨lo, hi⟩)
  | .assume c => (refine A c true).getD A
  | .acc _ _ => A

/-- The abstract state before instruction `pc` of a block entered in state `A`. -/
def absAt (A : AS) (ins : Array Ins) (pc : Nat) : AS := (ins.toList.take pc).foldl xfer A

def moveAbs (A : AS) (ms : List (Nat × Opnd)) : AS :=
  ms.foldl (fun acc m => acc.put m.1 (m.2.av A)) A

/-- `Y` is at least as precise as `X`. -/
def AV.le : AV → AV → Bool
  | _, none => true
  | some I, some J => decide (J.lo ≤ I.lo) && decide (I.hi ≤ J.hi)
  | none, some _ => false

def AV.empty : AV → Bool
  | some I => decide (I.hi < I.lo)
  | none => false

/-- `X` holds wherever `Y` does (`Y` with an empty interval holds nowhere). -/
def leqAS (X Y : AS) : Bool :=
  X.size == Y.size && ((List.range Y.size).any (fun i => AV.empty (Y.get i)) ||
    (List.range X.size).all fun i => AV.le (Y.get i) (X.get i))

def AV.memB (x : Int) : AV → Bool
  | none => true
  | some I => decide (I.lo ≤ x) && decide (x ≤ I.hi)

def edgeOK (inv : Array AS) (A : AS) (ce : Cond × Edge) : Bool :=
  match refine A ce.1 true with
  | none => true
  | some A' => leqAS (inv.getD ce.2.tgt #[]) (moveAbs A' ce.2.moves)

def Prog.termOf (p : Prog) (b : Nat) : List (Cond × Edge) := (p.blocks[b]?.map (·.term)).getD []

/-- `inv` is an inductive invariant of `p`. -/
def checkProg (p : Prog) (inv : Array AS) : Bool :=
  let A0 := inv.getD 0 #[]
  A0.size == p.nregs && (List.range p.nregs).all (fun i => AV.memB 0 (A0.get i)) &&
  (List.range p.blocks.size).all fun b =>
    let ins := p.insOf b
    (p.termOf b).all (edgeOK inv (absAt (inv.getD b #[]) ins ins.size))

def invAt (p : Prog) (inv : Array AS) (s : St) : AS :=
  absAt (inv.getD s.blk #[]) (p.insOf s.blk) s.pc

/-! ### Exact anchored operations -/

/-- When an anchored operation computes its exact value: its operands are read without a wrap
(in the range of the operation's reading) and the operation itself cannot wrap (`shl` when both
operands are non-negative, the shift amount is below `w`, and `I.hi * 2^J.hi < 2^w`; `sdiv`, `srem`
and `ashr` only on non-negative operands). -/
def anchFits (op : AOp) (w : Nat) (X Y : AV) : Bool :=
  match op with
  | .shl =>
    match X, Y with
    | some I, some J =>
      decide (0 ≤ I.lo) && decide (0 ≤ J.lo) && decide (J.hi < (w : Int)) &&
        decide (I.hi < pw w) && decide (I.hi * pw J.hi.toNat < pw w)
    | _, _ => false
  | .smin | .smax => fitsS w X && fitsS w Y
  | .ashr | .sdiv | .srem => decide (0 < w) && fitsU (w - 1) X && fitsU (w - 1) Y
  | _ => fitsU w X && fitsU w Y

/-! ### Exact registers -/

def inC (C : Array Bool) : Opnd → Bool
  | .r i => C.getD i false
  | .k _ => true

def cleanIns (A : AS) (C : Array Bool) : Ins → Bool
  | .ring _ d a b | .select d _ a b => !C.getD d false || (inC C a && inC C b)
  | .anch op d w a b => !C.getD d false || (inC C a && inC C b && anchFits op w (a.av A) (b.av A))
  | .sext d w a => !C.getD d false || (inC C a && fitsS w (a.av A))
  | .zext d w a => !C.getD d false || (inC C a && fitsU w (a.av A))
  | .copy d a => !C.getD d false || inC C a
  | _ => true

/-- `cleanIns` along a block, in one pass. -/
def cleanScan (C : Array Bool) : AS → List Ins → Bool
  | _, [] => true
  | A, i :: is => cleanIns A C i && cleanScan C (xfer A i) is

/-- `C` is a set of registers that never hold a wrapped-then-widened value. -/
def cleanOK (p : Prog) (inv : Array AS) (C : Array Bool) : Bool :=
  (List.range p.blocks.size).all fun b =>
    cleanScan C (inv.getD b #[]) (p.insOf b).toList &&
    (p.termOf b).all fun ce => ce.2.moves.all fun m => !C.getD m.1 false || inC C m.2

def accClean (A : AS) (C : Array Bool) (a : Opnd) : Bool := inC C a && fitsS 64 (a.av A)

end AIRLean.Overflow
