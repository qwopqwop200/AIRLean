/-!
# The integer model of the 32-bit index overflow analysis

`airlean/checks/overflow.py` (calling `airlean-bin overflowcheck`) asks, for every buffer access of a kernel, whether the byte offset the IR
computes in wrapping 32-bit (or 16-bit) arithmetic can differ from the exact offset. This file
is the model that question is asked in: a small register program (`Prog`) that
`Overflow.Lower` produces from the AIR AST, with a nondeterministic step relation.

Every register holds a pair `(ir, ex)` of integers:
* `ir` is the value the IR computes. It is a representative: the IR's `w`-bit value is
  `ir mod 2^w`. Ring operations (`add`, `sub`, `mul`, constant `shl`) act on representatives,
  which is exact modulo `2^w`; every operation that reads a value as a number (an extension, a
  comparison, a division, a shift right, a bitwise operation, `min`/`max`) reads the canonical
  signed or unsigned value of its low `w` bits.
* `ex` is the exact value of the same expression on unbounded integers: `sext`/`zext` keep the
  source value, and the other operations that read numbers act on the values themselves
  (`AOp.fx`). So a narrow value that left its type's range and was then read as a number makes
  `ir` and `ex` differ: the wrap the overflow analysis hunts.

Sources (kernel arguments, thread ids, loaded values, results of calls) are `havoc`s: any value
in a range. The ranges are the assumptions of the analysis (types, the realism assumptions of
`docs/analyses.md`, or the recorded sizes of a launch). Poison results (division by zero, an
over-wide shift) are also chosen freely.
-/

namespace AIRLean.Overflow

/-- `2^w` as an integer. -/
def pw (w : Nat) : Int := 2 ^ w

/-- The unsigned value of the low `w` bits. -/
def canonU (w : Nat) (x : Int) : Int := x % pw w

/-- The signed (two's complement) value of the low `w` bits. -/
def canonS (w : Nat) (x : Int) : Int :=
  if x % pw w < pw (w - 1) then x % pw w else x % pw w - pw w

theorem pw_pos (w : Nat) : 0 < pw w := Int.pow_pos (by decide)

theorem pw_succ (w : Nat) : pw (w + 1) = 2 * pw w := by
  unfold pw; rw [Int.pow_succ]; exact Int.mul_comm _ _

theorem canonU_range (w : Nat) (x : Int) : 0 ≤ canonU w x ∧ canonU w x < pw w :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt (pw_pos w)), Int.emod_lt_of_pos _ (pw_pos w)⟩

theorem canonU_eq {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < pw w) : canonU w x = x :=
  Int.emod_eq_of_lt h0 h1

theorem canonS_range (w : Nat) (hw : 0 < w) (x : Int) :
    -pw (w - 1) ≤ canonS w x ∧ canonS w x < pw (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have hs := pw_succ v
  have := canonU_range (v + 1) x
  unfold canonU at this
  unfold canonS
  simp only [Nat.add_sub_cancel]
  split <;> omega

theorem canonS_eq {w : Nat} {x : Int} (hw : 0 < w) (h0 : -pw (w - 1) ≤ x)
    (h1 : x < pw (w - 1)) : canonS w x = x := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0 h1 ⊢
  have hs := pw_succ v
  have hp := pw_pos v
  unfold canonS
  simp only [Nat.add_sub_cancel]
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega)]; simp [h1]
  · have e : x % pw (v + 1) = x + pw (v + 1) := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e]; split <;> omega

inductive Opnd where
  | r (i : Nat)
  | k (v : Int)
  deriving Repr, Inhabited, BEq

/-- Registers: `(ir, ex)` pairs. Registers past the end read `(0, 0)`. -/
abbrev Regs := Array (Int × Int)

def Regs.get (s : Regs) (i : Nat) : Int × Int := s[i]?.getD (0, 0)
def Regs.put (s : Regs) (i : Nat) (v : Int × Int) : Regs := s.setIfInBounds i v

def Opnd.ir (s : Regs) : Opnd → Int
  | .r i => (s.get i).1
  | .k v => v

def Opnd.ex (s : Regs) : Opnd → Int
  | .r i => (s.get i).2
  | .k v => v

inductive Pred where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving Repr, Inhabited, BEq, DecidableEq

def Pred.signed : Pred → Bool
  | .slt | .sle | .sgt | .sge => true
  | _ => false

def Pred.holds : Pred → Int → Int → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .ult, x, y | .slt, x, y => decide (x < y)
  | .ule, x, y | .sle, x, y => decide (x ≤ y)
  | .ugt, x, y | .sgt, x, y => decide (y < x)
  | .uge, x, y | .sge, x, y => decide (y ≤ x)

/-- What a comparison reads of a `w`-bit value. -/
def Pred.read (p : Pred) (w : Nat) (x : Int) : Int :=
  if p.signed then canonS w x else canonU w x

inductive Cond where
  | cmp (p : Pred) (w : Nat) (a b : Opnd)
  | and (c d : Cond)
  | or (c d : Cond)
  | not (c : Cond)
  | lit (b : Bool)
  /-- The representative itself lies in `[lo, hi]`: an assumption that a value never left its
  type's range (a loop counter that does not wrap), not something the IR tests. -/
  | rng (a : Opnd) (lo hi : Int)
  deriving Repr, Inhabited

/-- Conditions read the IR values (control follows the IR). -/
def Cond.eval (s : Regs) : Cond → Bool
  | .cmp p w a b => p.holds (p.read w (a.ir s)) (p.read w (b.ir s))
  | .and c d => c.eval s && d.eval s
  | .or c d => c.eval s || d.eval s
  | .not c => !c.eval s
  | .lit b => b
  | .rng a lo hi => decide (lo ≤ a.ir s ∧ a.ir s ≤ hi)

inductive ROp where
  | add | sub | mul
  deriving Repr, Inhabited, BEq

def ROp.f : ROp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- Operations that read their operands as numbers. Their result is canonical. -/
inductive AOp where
  | udiv | urem | sdiv | srem | lshr | ashr | shl | and | or | xor | umin | umax | smin | smax
  deriving Repr, Inhabited, BEq

/-- `h` is the value a poison/UB result takes (division by zero, signed division overflow, a shift by `w` or more). -/
def AOp.f (op : AOp) (w : Nat) (x y h : Int) : Int :=
  let a := canonU w x
  let b := canonU w y
  let sa := canonS w x
  let sb := canonS w y
  match op with
  | .udiv => canonU w (if b = 0 then h else a / b)
  | .urem => canonU w (if b = 0 then h else a % b)
  | .sdiv => canonS w (if sb = 0 ∨ (0 < w ∧ sa = -pw (w - 1) ∧ sb = -1) then h else sa.tdiv sb)
  | .srem => canonS w (if sb = 0 ∨ (0 < w ∧ sa = -pw (w - 1) ∧ sb = -1) then h else sa.tmod sb)
  | .lshr => canonU w (if b < w then a / 2 ^ b.toNat else h)
  | .ashr => canonS w (if b < w then sa / 2 ^ b.toNat else h)
  | .shl => canonU w (if b < w then a * 2 ^ b.toNat else h)
  | .and => canonU w (Int.ofNat (a.toNat &&& b.toNat))
  | .or => canonU w (Int.ofNat (a.toNat ||| b.toNat))
  | .xor => canonU w (Int.ofNat (a.toNat ^^^ b.toNat))
  | .umin => canonU w (min a b)
  | .umax => canonU w (max a b)
  | .smin => canonS w (min sa sb)
  | .smax => canonS w (max sa sb)

/-- The exact value: the same operation on the unbounded values, with no canonical reads (so a
wrap upstream stays visible); a poison result is the IR's. -/
def AOp.fx (op : AOp) (w : Nat) (x y h : Int) : Int :=
  match op with
  | .udiv =>
    let a := if x < 0 then canonU w x else x
    let b := if y < 0 then canonU w y else y
    if b = 0 then canonU w h else a / b
  | .urem =>
    let a := if x < 0 then canonU w x else x
    let b := if y < 0 then canonU w y else y
    if b = 0 then canonU w h else a % b
  | .sdiv => if y = 0 ∨ (0 < w ∧ x = -pw (w - 1) ∧ y = -1) then canonS w h else x.tdiv y
  | .srem => if y = 0 ∨ (0 < w ∧ x = -pw (w - 1) ∧ y = -1) then canonS w h else x.tmod y
  | .lshr =>
    let a := if x < 0 then canonU w x else x
    if 0 ≤ y ∧ y < w then a / 2 ^ y.toNat else canonU w h
  | .ashr => if 0 ≤ y ∧ y < w then x / 2 ^ y.toNat else canonS w h
  | .shl => if 0 ≤ y ∧ y < w then x * 2 ^ y.toNat else canonU w h
  | .and =>
    if 0 ≤ x ∧ 0 ≤ y then Int.ofNat (x.toNat &&& y.toNat)
    else if 0 ≤ y then Int.ofNat ((canonU w x).toNat &&& y.toNat)
    else if 0 ≤ x then Int.ofNat (x.toNat &&& (canonU w y).toNat)
    else canonS w (Int.ofNat ((canonU w x).toNat &&& (canonU w y).toNat))
  | .or =>
    if 0 ≤ x ∧ 0 ≤ y then Int.ofNat (x.toNat ||| y.toNat)
    else canonS w (Int.ofNat ((canonU w x).toNat ||| (canonU w y).toNat))
  | .xor =>
    if 0 ≤ x ∧ 0 ≤ y then Int.ofNat (x.toNat ^^^ y.toNat)
    else canonS w (Int.ofNat ((canonU w x).toNat ^^^ (canonU w y).toNat))
  | .umin | .smin => min x y
  | .umax | .smax => max x y

def AOp.signedRes : AOp → Bool
  | .sdiv | .srem | .ashr | .smin | .smax => true
  | _ => false

inductive Ins where
  | ring (op : ROp) (d : Nat) (a b : Opnd)
  /-- Sign-extend the low `w` bits (also a GEP index narrower than 64 bits). -/
  | sext (d w : Nat) (a : Opnd)
  | zext (d w : Nat) (a : Opnd)
  | anch (op : AOp) (d w : Nat) (a b : Opnd)
  /-- `trunc`, `freeze`, an integer `bitcast`: the representative is kept. -/
  | copy (d : Nat) (a : Opnd)
  | setc (d : Nat) (c : Cond)
  | select (d : Nat) (c : Cond) (a b : Opnd)
  | havoc (d : Nat) (lo hi : Int)
  | assume (c : Cond)
  /-- A buffer access at byte offset `a`: no effect, a point where the claims are made. -/
  | acc (id : Nat) (a : Opnd)
  deriving Repr, Inhabited

def bit (b : Bool) : Int := if b then 1 else 0

def execIns (s : Regs) (h : Int) : Ins → Option Regs
  | .ring op d a b => some (s.put d (op.f (a.ir s) (b.ir s), op.f (a.ex s) (b.ex s)))
  | .sext d w a => some (s.put d (canonS w (a.ir s), a.ex s))
  | .zext d w a => some (s.put d (canonU w (a.ir s), a.ex s))
  | .anch op d w a b => some (s.put d (op.f w (a.ir s) (b.ir s) h, op.fx w (a.ex s) (b.ex s) h))
  | .copy d a => some (s.put d (a.ir s, a.ex s))
  | .setc d c => some (s.put d (bit (c.eval s), bit (c.eval s)))
  | .select d c a b => some (s.put d (if c.eval s then (a.ir s, a.ex s) else (b.ir s, b.ex s)))
  | .havoc d lo hi => if lo ≤ h ∧ h ≤ hi then some (s.put d (h, h)) else none
  | .assume c => if c.eval s then some s else none
  | .acc _ _ => some s

structure Edge where
  tgt : Nat
  /-- Phi moves, done in parallel. -/
  moves : List (Nat × Opnd)
  deriving Repr, Inhabited

structure Blk where
  ins : Array Ins
  /-- The edges a terminator may take: one whose condition holds (none for `ret`). -/
  term : List (Cond × Edge)
  deriving Repr, Inhabited

structure Prog where
  blocks : Array Blk
  nregs : Nat
  deriving Repr, Inhabited

def applyMoves (s : Regs) (ms : List (Nat × Opnd)) : Regs :=
  ms.foldl (fun acc m => acc.put m.1 (m.2.ir s, m.2.ex s)) s

structure St where
  blk : Nat
  pc : Nat
  regs : Regs
  deriving Inhabited

def Prog.init (p : Prog) : St := ⟨0, 0, Array.replicate p.nregs (0, 0)⟩

def Prog.insOf (p : Prog) (b : Nat) : Array Ins := (p.blocks[b]?.map (·.ins)).getD #[]

/-- One step with havoc choice `h` and edge choice `k`. -/
def Prog.step (p : Prog) (s : St) (h : Int) (k : Nat) : Option St :=
  match p.blocks[s.blk]? with
  | none => none
  | some b =>
    match b.ins[s.pc]? with
    | some i => (execIns s.regs h i).map fun r => { s with pc := s.pc + 1, regs := r }
    | none =>
      match b.term[k]? with
      | some (c, e) =>
        if s.pc = b.ins.size ∧ c.eval s.regs = true then
          some ⟨e.tgt, 0, applyMoves s.regs e.moves⟩
        else none
      | none => none

/-- The states some execution of the program reaches. -/
inductive Reach (p : Prog) : St → Prop
  | init : Reach p p.init
  | step {s t : St} {h : Int} {k : Nat} : Reach p s → p.step s h k = some t → Reach p t

end AIRLean.Overflow
