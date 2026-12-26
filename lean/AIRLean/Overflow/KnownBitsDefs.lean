/-!
# Known-bits abstract domain runtime definitions (`Overflow/KnownBitsDefs`)
-/

namespace AIRLean

structure KnownBits (w : Nat) where
  zeroMask : BitVec w
  oneMask : BitVec w
  deriving Repr, DecidableEq, Inhabited

namespace KnownBits

def top (w : Nat) : KnownBits w := ⟨0#w, 0#w⟩
def const {w : Nat} (c : BitVec w) : KnownBits w := ⟨~~~c, c⟩
def not {w : Nat} (a : KnownBits w) : KnownBits w := ⟨a.oneMask, a.zeroMask⟩
def and {w : Nat} (a b : KnownBits w) : KnownBits w := ⟨a.zeroMask ||| b.zeroMask, a.oneMask &&& b.oneMask⟩
def or {w : Nat} (a b : KnownBits w) : KnownBits w := ⟨a.zeroMask &&& b.zeroMask, a.oneMask ||| b.oneMask⟩
def xor {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨(a.zeroMask &&& b.zeroMask) ||| (a.oneMask &&& b.oneMask),
   (a.zeroMask &&& b.oneMask) ||| (a.oneMask &&& b.zeroMask)⟩
def shl {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w :=
  ⟨(a.zeroMask <<< k) ||| ~~~(BitVec.allOnes w <<< k), a.oneMask <<< k⟩
def lshr {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w :=
  ⟨(a.zeroMask >>> k) ||| ~~~(BitVec.allOnes w >>> k), a.oneMask >>> k⟩

def add {w : Nat} (a b : KnownBits w) : KnownBits w :=
  let aMax := ~~~a.zeroMask; let bMax := ~~~b.zeroMask
  xor (xor a b) ⟨~~~((aMax + bMax) ^^^ aMax ^^^ bMax), (a.oneMask + b.oneMask) ^^^ a.oneMask ^^^ b.oneMask⟩

def sub {w : Nat} (a b : KnownBits w) : KnownBits w := add a (add (not b) (const 1#w))
def mulPow2 {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w := shl a k
def zext {w : Nat} (a : KnownBits w) (w' : Nat) : KnownBits w' :=
  ⟨a.zeroMask.setWidth w' ||| ~~~((BitVec.allOnes w).setWidth w'), a.oneMask.setWidth w'⟩
def trunc {w : Nat} (a : KnownBits w) (w' : Nat) : KnownBits w' :=
  ⟨a.zeroMask.setWidth w', a.oneMask.setWidth w'⟩
def sext {aw : Nat} (a : KnownBits aw) (w : Nat) : KnownBits w :=
  if aw == 0 then const 0#w else
  let extMask := ~~~((BitVec.allOnes aw).setWidth w)
  ⟨a.zeroMask.setWidth w ||| (if a.zeroMask.msb then extMask else 0#w),
   a.oneMask.setWidth w ||| (if a.oneMask.msb then extMask else 0#w)⟩
def extract {aw : Nat} (a : KnownBits aw) (lo w : Nat) : KnownBits w :=
  ⟨a.zeroMask.extractLsb' lo w ||| ~~~((BitVec.allOnes aw).extractLsb' lo w), a.oneMask.extractLsb' lo w⟩
def concat {hw lw : Nat} (hi : KnownBits hw) (lo : KnownBits lw) : KnownBits (hw + lw) :=
  ⟨hi.zeroMask ++ lo.zeroMask, hi.oneMask ++ lo.oneMask⟩
def concatW (hw w : Nat) (hi : KnownBits hw) (lo : KnownBits (w - hw)) : KnownBits w := trunc (concat hi lo) w
def join {w : Nat} (a b : KnownBits w) : KnownBits w := ⟨a.zeroMask &&& b.zeroMask, a.oneMask &&& b.oneMask⟩
def uMin {w : Nat} (kb : KnownBits w) : Nat := kb.oneMask.toNat
def uMax {w : Nat} (kb : KnownBits w) : Nat := (~~~kb.zeroMask).toNat
def ofRange (w : Nat) (lo hi : Nat) : KnownBits w :=
  if hi < 2 ^ w ∧ lo ≤ hi then
    let diff := lo ^^^ hi
    let k := if diff == 0 then 0 else Nat.log2 diff + 1
    let mask := BitVec.allOnes w <<< k; let loBV := BitVec.ofNat w lo
    ⟨(~~~loBV) &&& mask, loBV &&& mask⟩
  else top w

def isConst {w : Nat} (kb : KnownBits w) : Bool := (kb.zeroMask ||| kb.oneMask) == BitVec.allOnes w

end KnownBits
end AIRLean
