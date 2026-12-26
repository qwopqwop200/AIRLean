/-!
# Known-bits abstract domain runtime definitions (`Overflow/KnownBitsDefs`)

Executable `KnownBits` structure and transfer functions decoupled from the soundness proofs in
`AIRLean.Overflow.KnownBits` so runtime consumers (`CheckDefs`, `ShiftAlignCheckDefs`,
`airlean-bin`) do not pull the bitvector proof stack.
-/

namespace AIRLean

/-- Abstract bit-level knowledge about a `w`-bit value:
* bit `i` of `zeroMask` is `1` when bit `i` is known to be `0`;
* bit `i` of `oneMask` is `1` when bit `i` is known to be `1`. -/
structure KnownBits (w : Nat) where
  zeroMask : BitVec w
  oneMask : BitVec w
  deriving Repr, DecidableEq, Inhabited

namespace KnownBits

/-! ## Constructors and transfer functions -/

def top (w : Nat) : KnownBits w := ⟨0#w, 0#w⟩

def const {w : Nat} (c : BitVec w) : KnownBits w := ⟨~~~c, c⟩

def not {w : Nat} (a : KnownBits w) : KnownBits w := ⟨a.oneMask, a.zeroMask⟩

def and {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask ||| b.zeroMask, a.oneMask &&& b.oneMask⟩

def or {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask &&& b.zeroMask, a.oneMask ||| b.oneMask⟩

def xor {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨(a.zeroMask &&& b.zeroMask) ||| (a.oneMask &&& b.oneMask),
   (a.zeroMask &&& b.oneMask) ||| (a.oneMask &&& b.zeroMask)⟩

def shl {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w :=
  ⟨(a.zeroMask <<< k) ||| ~~~(BitVec.allOnes w <<< k), a.oneMask <<< k⟩

def lshr {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w :=
  ⟨(a.zeroMask >>> k) ||| ~~~(BitVec.allOnes w >>> k), a.oneMask >>> k⟩

/-- Exact O(1) ripple-carry known-bits addition (matching LLVM `KnownBits::computeForAddSub`). -/
def add {w : Nat} (a b : KnownBits w) : KnownBits w :=
  let aMax := ~~~a.zeroMask
  let bMax := ~~~b.zeroMask
  let minCarry := (a.oneMask + b.oneMask) ^^^ a.oneMask ^^^ b.oneMask
  let maxCarry := (aMax + bMax) ^^^ aMax ^^^ bMax
  xor (xor a b) ⟨~~~maxCarry, minCarry⟩

/-- Subtraction via two's complement `x - y = x + (~~~y + 1)`. -/
def sub {w : Nat} (a b : KnownBits w) : KnownBits w :=
  add a (add (not b) (const 1#w))

/-- Multiplication by `2 ^ k` (`x * 2^k = x <<< k` in `BitVec w`). -/
def mulPow2 {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w :=
  shl a k

/-- Zero-extension from `w` to `w'` bits (`w ≤ w'` sets bits `≥ w` to known `0`). -/
def zext {w : Nat} (a : KnownBits w) (w' : Nat) : KnownBits w' :=
  ⟨a.zeroMask.setWidth w' ||| ~~~((BitVec.allOnes w).setWidth w'), a.oneMask.setWidth w'⟩

/-- Truncation from `w` to `w'` bits. -/
def trunc {w : Nat} (a : KnownBits w) (w' : Nat) : KnownBits w' :=
  ⟨a.zeroMask.setWidth w', a.oneMask.setWidth w'⟩

/-- Sign-extension (or truncation) from `aw` to `w` bits. -/
def sext {aw : Nat} (a : KnownBits aw) (w : Nat) : KnownBits w :=
  if aw == 0 then const 0#w
  else
    let extMask := ~~~((BitVec.allOnes aw).setWidth w)
    ⟨a.zeroMask.setWidth w ||| (if a.zeroMask.msb then extMask else 0#w),
     a.oneMask.setWidth w ||| (if a.oneMask.msb then extMask else 0#w)⟩

/-- Extract `w` bits starting at bit position `lo` (bits beyond `aw` are known `0`). -/
def extract {aw : Nat} (a : KnownBits aw) (lo w : Nat) : KnownBits w :=
  ⟨a.zeroMask.extractLsb' lo w ||| ~~~((BitVec.allOnes aw).extractLsb' lo w),
   a.oneMask.extractLsb' lo w⟩

/-- Bit-vector concatenation `hi ++ lo`. -/
def concat {hw lw : Nat} (hi : KnownBits hw) (lo : KnownBits lw) : KnownBits (hw + lw) :=
  ⟨hi.zeroMask ++ lo.zeroMask, hi.oneMask ++ lo.oneMask⟩

/-- Concatenation resized to width `w`, matching `Symb.Op.concat` (`(hi ++ lo).setWidth w`). -/
def concatW (hw w : Nat) (hi : KnownBits hw) (lo : KnownBits (w - hw)) : KnownBits w :=
  trunc (concat hi lo) w

/-- Lattice join (least upper bound) of two `KnownBits` elements. -/
def join {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask &&& b.zeroMask, a.oneMask &&& b.oneMask⟩

/-- Unsigned lower bound implied by known `1` bits. -/
def uMin {w : Nat} (kb : KnownBits w) : Nat := kb.oneMask.toNat

/-- Unsigned upper bound implied by known `0` bits. -/
def uMax {w : Nat} (kb : KnownBits w) : Nat := (~~~kb.zeroMask).toNat

/-- Known bits implied by an unsigned interval `[lo, hi]` (common high prefix). -/
def ofRange (w : Nat) (lo hi : Nat) : KnownBits w :=
  if hi < 2 ^ w ∧ lo ≤ hi then
    let diff := lo ^^^ hi
    let k := if diff == 0 then 0 else Nat.log2 diff + 1
    let mask := BitVec.allOnes w <<< k
    let loBV := BitVec.ofNat w lo
    ⟨(~~~loBV) &&& mask, loBV &&& mask⟩
  else top w

/-- Whether every bit of `kb` is known (`zeroMask ||| oneMask == allOnes`). -/
def isConst {w : Nat} (kb : KnownBits w) : Bool :=
  (kb.zeroMask ||| kb.oneMask) == BitVec.allOnes w

end KnownBits
end AIRLean
