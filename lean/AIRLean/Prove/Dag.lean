import AIRLean.Symb.Formula
import AIRLean.Symb.SimpDefs
import AIRLean.Sem.Float
import AIRLean.Sem.Group
import Std.Data.HashMap

/-!
# Terms of prove mode

Prove mode evaluates a kernel over symbolic inputs. Its values are nodes of one growing
`Symb.Prog` (`Dag`), the formula language `symbcheck` decides: bit-vector operations with their
SMT-LIB meaning (`Symb.Node.sem`). Two kinds of `var` node stand for what bit-vector operations
cannot express:
* **inputs**: the byte of shared memory at a location before the launch (`Dag.inputs`);
* **opaque operations** (`Dag.opq`): float arithmetic, comparisons and conversions of
  `Sem.Float`, applied to earlier nodes (the node's operands `a`, `b`, `c`). Their meaning is the
  `Sem.Float` function itself (`Opq.eval`).

A `Symb.Prog` is valid when its goal holds for *every* value of its `var` nodes, so a validity
proof also covers the one assignment that gives each opaque node the value of its operation
(`Dag.Consistent`): an opaque node is an unknown to the SAT solver, which is sound (it may only
make a true goal unprovable). Nodes are hash-consed, so the kernel and the specification share
the node of the same operation on the same operands, and equal terms are equal by construction.

Constant operands are folded when a node is built (`Node.sem` on immediates, `Opq.eval` on
immediates), so the thread and group ids of a concrete launch give concrete control flow.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem

/-- An operation the bit-vector language does not have. Floats are `k.bits`-bit nodes holding the
exact low-bit pattern of `Val.flt k`; comparisons and validity predicates are 1-bit nodes;
float-to-int conversions are `w`-bit nodes. -/
inductive Opq where
  /-- `Float.binop`: operands `a`, `b`. -/
  | fbin (op : Float.FBin) (k : FKind) (ftz : Bool)
  /-- `Float.fcmp`: 1 when true. -/
  | fcmp (p : FCmp) (k : FKind) (ftz : Bool)
  | fneg (k : FKind)
  /-- `Float.fma` (also `llvm.fmuladd`): operands `a`, `b`, `c`. -/
  | fma (k : FKind) (ftz : Bool)
  | fpext (k ko : FKind) (ftz : Bool)
  | fptrunc (k ko : FKind) (ftz : Bool)
  /-- `Float.itof` of a `w`-bit integer node. -/
  | itof (signed : Bool) (w : Nat) (ko : FKind)
  /-- Whether `Float.fptoi signed w k a` is non-poison (`some`). -/
  | ftoiOk (signed : Bool) (w : Nat) (k : FKind)
  /-- `Float.fptoi signed w k a` (`getD 0` when poison; guarded by `ftoiOk`). -/
  | ftoi (signed : Bool) (w : Nat) (k : FKind)
  /-- `air.convert.f.*.f.*` (`Float.convertF`). -/
  | fconvert (k ko : FKind) (ftz : Bool)
  /-- `air.convert.f.*.[su]*` (`Float.fz32 ko ftz (Float.itof ...).bits`). -/
  | airItof (signed : Bool) (w : Nat) (ko : FKind) (ftz : Bool)
  /-- `air.convert.[su].*.f.*` (`Float.fsat`, saturating, never poison). -/
  | fsatI (signed : Bool) (w : Nat) (k : FKind) (ftz : Bool)
  /-- `llvm.fabs` / `air.fabs` (`Float.fabs`). -/
  | fabs (k : FKind)
  /-- `llvm.minnum`/`maxnum`, `air.fmin`/`fmax` (`Float.minmax`). -/
  | fminmax (isMax : Bool) (k : FKind) (ftz : Bool)
  /-- `floor`/`ceil`/`trunc`/`rint`/`round`/`nearbyint`/`roundeven` (`Float.roundOp`). -/
  | fround (mode : Float.RMode) (keepNaN : Bool) (k : FKind) (ftz : Bool)
  /-- `air.saturate` (`Float.saturate`). -/
  | fsat (k : FKind) (ftz : Bool)
  /-- `air.clamp` on floats (`Float.clamp`). -/
  | fclamp (k : FKind) (ftz : Bool)
  /-- `air.fmax3` / `air.fmin3` (`Float.fmax3`). -/
  | fmax3 (isMax : Bool) (k : FKind) (ftz : Bool)
  /-- `air.fmedian3` (`Float.fmedian3`). -/
  | fmedian3 (k : FKind) (ftz : Bool)
  /-- `air.sqrt` (`Float.sqrt`). -/
  | fsqrt (k : FKind) (ftz : Bool)
  /-- `air.fdim` (`Float.fdim`). -/
  | fdim (k : FKind) (ftz : Bool)
  /-- `air.fmod` (`Float.fmod`). -/
  | fmod (k : FKind) (ftz : Bool)
  /-- `air.step` (`Float.step`). -/
  | fstep (k : FKind) (ftz : Bool)
  /-- `air.divide` (`Float.binop .div` on `.float`, else `Float.wrapBin .div`). -/
  | fdivide (k : FKind) (ftz : Bool)
  /-- `Group.fpick`: SIMD float min/max pair step. -/
  | fpick (isMax fz : Bool) (k : FKind)
  /-- `Float.flush`: subnormal flush (SIMD exclusive float prefix scan). -/
  | fflush (k : FKind)
  /-- `Group.fmaF32`: fp32 `simdgroup_matrix` multiply-accumulate FMA step. -/
  | mmaFma32 (ftz : Bool)
  /-- `Float.cvtR k .float (Float.roundE .float)`: `simdgroup_matrix` fp16/bf16 → fp32 promotion. -/
  | mmaCvtF32 (k : FKind)
  /-- `Float.cvtR .float .bfloat Float.roundBf`: `simdgroup_matrix` fp32 → bf16 result conversion. -/
  | mmaCvtBf
  deriving BEq, Repr, Inhabited

def FBin.code : Float.FBin → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .rem => 4

def RMode.code : Float.RMode → Nat
  | .floor => 0 | .ceil => 1 | .trunc => 2 | .rint => 3 | .away => 4

instance : Hashable Opq where
  hash
    | .fbin op k ftz => mixHash 1 (mixHash (hash (FBin.code op)) (mixHash (hash k) (hash ftz)))
    | .fcmp p k ftz => mixHash 2 (mixHash (hash (reprStr p)) (mixHash (hash k) (hash ftz)))
    | .fneg k => mixHash 3 (hash k)
    | .fma k ftz => mixHash 4 (mixHash (hash k) (hash ftz))
    | .fpext k ko ftz => mixHash 5 (mixHash (hash k) (mixHash (hash ko) (hash ftz)))
    | .fptrunc k ko ftz => mixHash 6 (mixHash (hash k) (mixHash (hash ko) (hash ftz)))
    | .itof s w ko => mixHash 7 (mixHash (hash s) (mixHash (hash w) (hash ko)))
    | .ftoiOk s w k => mixHash 8 (mixHash (hash s) (mixHash (hash w) (hash k)))
    | .ftoi s w k => mixHash 9 (mixHash (hash s) (mixHash (hash w) (hash k)))
    | .fconvert k ko ftz => mixHash 10 (mixHash (hash k) (mixHash (hash ko) (hash ftz)))
    | .airItof s w ko ftz => mixHash 11 (mixHash (hash s) (mixHash (hash w) (mixHash (hash ko) (hash ftz))))
    | .fsatI s w k ftz => mixHash 12 (mixHash (hash s) (mixHash (hash w) (mixHash (hash k) (hash ftz))))
    | .fabs k => mixHash 13 (hash k)
    | .fminmax mx k ftz => mixHash 14 (mixHash (hash mx) (mixHash (hash k) (hash ftz)))
    | .fround m kn k ftz => mixHash 15 (mixHash (hash (RMode.code m)) (mixHash (hash kn) (mixHash (hash k) (hash ftz))))
    | .fsat k ftz => mixHash 16 (mixHash (hash k) (hash ftz))
    | .fclamp k ftz => mixHash 17 (mixHash (hash k) (hash ftz))
    | .fmax3 mx k ftz => mixHash 18 (mixHash (hash mx) (mixHash (hash k) (hash ftz)))
    | .fmedian3 k ftz => mixHash 19 (mixHash (hash k) (hash ftz))
    | .fsqrt k ftz => mixHash 20 (mixHash (hash k) (hash ftz))
    | .fdim k ftz => mixHash 21 (mixHash (hash k) (hash ftz))
    | .fmod k ftz => mixHash 22 (mixHash (hash k) (hash ftz))
    | .fstep k ftz => mixHash 23 (mixHash (hash k) (hash ftz))
    | .fdivide k ftz => mixHash 24 (mixHash (hash k) (hash ftz))
    | .fpick mx fz k => mixHash 25 (mixHash (hash mx) (mixHash (hash fz) (hash k)))
    | .fflush k => mixHash 26 (hash k)
    | .mmaFma32 ftz => mixHash 27 (hash ftz)
    | .mmaCvtF32 k => mixHash 28 (hash k)
    | .mmaCvtBf => mixHash 29 0

/-- Result width of an opaque operation: exact format width `k.bits` for floats, 1 for
comparisons/predicates, `w` for float-to-int conversions. -/
def Opq.width : Opq → Nat
  | .fcmp .. | .ftoiOk .. => 1
  | .ftoi _ w _ | .fsatI _ w _ _ => w
  | .fbin _ k _ | .fneg k | .fma k _ | .fabs k | .fminmax _ k _ | .fround _ _ k _
  | .fsat k _ | .fclamp k _ | .fmax3 _ k _ | .fmedian3 k _ | .fsqrt k _
  | .fdim k _ | .fmod k _ | .fstep k _ | .fdivide k _ | .fpick _ _ k | .fflush k => k.bits
  | .fpext _ ko _ | .fptrunc _ ko _ | .fconvert _ ko _ | .itof _ _ ko | .airItof _ _ ko _ => ko.bits
  | .mmaFma32 _ | .mmaCvtF32 _ => 32
  | .mmaCvtBf => 16

/-- Width at which operand `i` is read: `k.bits` for float operands, `w` for integer operands. -/
def Opq.argWidth : Opq → Nat → Nat
  | .itof _ w _, _ | .airItof _ w _ _, _ => w
  | .fbin _ k _, _ | .fcmp _ k _, _ | .fneg k, _ | .fma k _, _ | .fpext k _ _, _
  | .fptrunc k _ _, _ | .ftoiOk _ _ k, _ | .ftoi _ _ k, _ | .fconvert k _ _, _
  | .fsatI _ _ k _, _ | .fabs k, _ | .fminmax _ k _, _ | .fround _ _ k _, _
  | .fsat k _, _ | .fclamp k _, _ | .fmax3 _ k _, _ | .fmedian3 k _, _
  | .fsqrt k _, _ | .fdim k _, _ | .fmod k _, _ | .fstep k _, _ | .fdivide k _, _
  | .fpick _ _ k, _ | .fflush k, _ | .mmaCvtF32 k, _ => k.bits
  | .mmaFma32 _, _ | .mmaCvtBf, _ => 32

/-- The meaning of an opaque operation on its operands' values (as `Sem.Concrete` computes it on
`Val.flt` / `Val.int` bit patterns). -/
def Opq.eval (o : Opq) (x y z : UInt64) : UInt64 :=
  match o with
  | .fbin op k ftz => (Float.binop op k ftz x y).bits
  | .fcmp p k ftz => if Float.fcmp p k ftz x y then 1 else 0
  | .fneg k => Float.fneg k x
  | .fma k ftz => (Float.fma k ftz x y z).bits
  | .fpext k ko ftz => Float.fpext k ko ftz x
  | .fptrunc k ko ftz => Float.fptrunc k ko ftz x
  | .itof s w ko => (Float.itof s w ko x).bits
  | .ftoiOk s w k => if (Float.fptoi s w k x).isSome then 1 else 0
  | .ftoi s w k => (Float.fptoi s w k x).getD 0
  | .fconvert k ko ftz => (Float.convertF k ko ftz x).bits
  | .airItof s w ko ftz => Float.fz32 ko ftz (Float.itof s w ko x).bits
  | .fsatI s w k ftz => Float.fsat s w k ftz x
  | .fabs k => Float.fabs k x
  | .fminmax mx k ftz => Float.minmax mx false k ftz x y
  | .fround m kn k ftz => (Float.roundOp m kn k ftz x).bits
  | .fsat k ftz => Float.saturate k ftz x
  | .fclamp k ftz => Float.clamp k ftz x y z
  | .fmax3 mx k ftz => Float.fmax3 mx k ftz x y z
  | .fmedian3 k ftz => Float.fmedian3 k ftz x y z
  | .fsqrt k ftz => (Sem.Float.sqrt k ftz x).bits
  | .fdim k ftz => (Float.fdim k ftz x y).bits
  | .fmod k ftz => (Float.fmod k ftz x y).bits
  | .fstep k ftz => Float.step k ftz x y
  | .fdivide k ftz => (if k == .float then Float.binop .div k ftz x y else Float.wrapBin .div k ftz x y).bits
  | .fpick mx fz k => Group.fpick mx fz k x y
  | .fflush k => Float.flush k x
  | .mmaFma32 ftz => Group.fmaF32 ftz x y z
  | .mmaCvtF32 k => Float.cvtR k .float (Float.roundE .float) x
  | .mmaCvtBf => Float.cvtR .float .bfloat Float.roundBf x

/-- The DAG of a prove run: the nodes of a `Symb.Prog` and what its `var` nodes stand for. -/
structure Dag where
  nodes : Array Node := #[]
  /-- `var` nodes that are opaque operations (operands in the node's `a`, `b`, `c`). -/
  opq : Std.HashMap Nat Opq := {}
  /-- `var` nodes that are bytes of shared memory before the launch. -/
  inputs : Std.HashMap Nat Group.Loc := {}
  /-- `var` nodes that are bytes of shared memory after the launch (the spec's `after`). -/
  outputs : Std.HashMap Nat Group.Loc := {}
  /-- Hash-consing (hints: the node found is compared). -/
  cache : Std.HashMap Node Nat := {}
  opqCache : Std.HashMap (Opq × Arg × Arg × Arg) Nat := {}
  byteVar : Std.HashMap Group.Loc Nat := {}
  outVar : Std.HashMap Group.Loc Nat := {}
  deriving Inhabited

def immOf : Arg → Option Nat
  | .imm v => some v
  | .node _ => none

/-- Does the node read only immediates (so it has the same value under every assignment)? -/
def allImm (n : Node) : Bool :=
  match n.op with
  | .var => false
  | .const _ => true
  | .ite => (immOf n.a).isSome && (immOf n.b).isSome && (immOf n.c).isSome
  | .neg | .not | .zext | .sext | .extract _ => (immOf n.a).isSome
  | _ => (immOf n.a).isSome && (immOf n.b).isSome

/-- Add a node (not `var`): its value if all its operands are immediates, else the node, shared
with an equal earlier one. -/
def Dag.node (d : Dag) (n : Node) : Dag × Arg :=
  if allImm n then
    (d, .imm (n.sem 0 (fun _ => 0) (fun _ => ⟨0#0⟩)).toNat)
  else
    match d.cache.get? n with
    | some i => if d.nodes[i]? == some n then (d, .node i) else push d n
    | none => push d n
where
  push (d : Dag) (n : Node) : Dag × Arg :=
    -- the fields taken out first, so that they are extended in place, not copied
    let i := d.nodes.size
    let (nodes, cache) := (d.nodes, d.cache)
    let d := { d with nodes := #[], cache := {} }
    ({ d with nodes := nodes.push n, cache := cache.insert n i }, .node i)

/-- The byte at `l` before the launch. -/
def Dag.inputByte (d : Dag) (l : Group.Loc) : Dag × Arg :=
  match d.byteVar.get? l with
  | some i =>
    if d.inputs.get? i == some l && d.nodes[i]? == some { op := .var, w := 8 } then (d, .node i)
    else newInput d l
  | none => newInput d l
where
  newInput (d : Dag) (l : Group.Loc) : Dag × Arg :=
    let i := d.nodes.size
    let (nodes, inputs, byteVar) := (d.nodes, d.inputs, d.byteVar)
    let d := { d with nodes := #[], inputs := {}, byteVar := {} }
    ({ d with nodes := nodes.push { op := .var, w := 8 }, inputs := inputs.insert i l,
              byteVar := byteVar.insert l i }, .node i)

/-- The byte at `l` after the launch. -/
def Dag.outByte (d : Dag) (l : Group.Loc) : Dag × Arg :=
  match d.outVar.get? l with
  | some i =>
    if d.outputs.get? i == some l && d.nodes[i]? == some { op := .var, w := 8 } then (d, .node i)
    else newOutput d l
  | none => newOutput d l
where
  newOutput (d : Dag) (l : Group.Loc) : Dag × Arg :=
    let i := d.nodes.size
    let (nodes, outputs, outVar) := (d.nodes, d.outputs, d.outVar)
    let d := { d with nodes := #[], outputs := {}, outVar := {} }
    ({ d with nodes := nodes.push { op := .var, w := 8 }, outputs := outputs.insert i l,
              outVar := outVar.insert l i }, .node i)

/-- The value of an opaque operation on operand values read at its operand widths. -/
def Opq.evalA (o : Opq) (get : Nat → Symb.PBV) (a b c : Arg) : UInt64 :=
  o.eval (UInt64.ofNat (a.val get (o.argWidth 0)).toNat) (UInt64.ofNat (b.val get (o.argWidth 1)).toNat)
    (UInt64.ofNat (c.val get (o.argWidth 2)).toNat)

/-- Whether swapping operands `(a, b)` of `o` (keeping `c` fixed) is proved bit-exact in
`Sem.Float` on every valid `o.argWidth`-bit input (`Opq.eval_commAB`).
Note: `.mmaFma32` uses opaque `_root_.Float` multiplication in `Sem.Combine.fma32Fin` and cannot
be proved commutative in Lean's kernel without an axiom, so it stays `false`; `.fminmax`, `.fpick`,
`.fmax3`, and `.fmedian3` are not bit-exact commutative on ties (`+0`/`-0`, NaN payloads). -/
def Opq.commAB : Opq → Bool
  | .fbin .add _ _ => true
  | .fbin .mul _ _ => true
  | .fma _ _ => true
  | .fcmp .false _ _ | .fcmp .true _ _
  | .fcmp .oeq _ _ | .fcmp .one _ _
  | .fcmp .ueq _ _ | .fcmp .une _ _
  | .fcmp .ord _ _ | .fcmp .uno _ _ => true
  | _ => false

/-- An opaque operation on `a`, `b`, `c` (unused operands `.imm 0`): computed if they are
immediates; operands `(a, b)` of bit-exact commutative operations (`Opq.commAB`) are ordered by
`Symb.Arg.lt` so swapped calls share the same node ID. -/
def Dag.opaque (d : Dag) (o : Opq) (a : Arg) (b : Arg := .imm 0) (c : Arg := .imm 0) :
    Dag × Arg :=
  let (a, b) := if o.commAB && b.lt a then (b, a) else (a, b)
  match a, b, c with
  | .imm _, .imm _, .imm _ =>
    (d, .imm ((o.evalA (fun _ => ⟨0#0⟩) a b c).toNat % 2 ^ o.width))
  | _, _, _ =>
    match d.opqCache.get? (o, a, b, c) with
    | some i =>
      if d.opq.get? i == some o && d.nodes[i]? == some { op := .var, w := o.width, a, b, c } then
        (d, .node i)
      else newOpaque d o a b c
    | none => newOpaque d o a b c
where
  newOpaque (d : Dag) (o : Opq) (a b c : Arg) : Dag × Arg :=
    let i := d.nodes.size
    let (nodes, opq, opqCache) := (d.nodes, d.opq, d.opqCache)
    let d := { d with nodes := #[], opq := {}, opqCache := {} }
    ({ d with nodes := nodes.push { op := .var, w := o.width, a, b, c },
              opq := opq.insert i o, opqCache := opqCache.insert (o, a, b, c) i }, .node i)

/-! ## Building blocks -/

def Dag.un (d : Dag) (op : Symb.Op) (w : Nat) (a : Arg) : Dag × Arg := d.node { op, w, a }

/-- A comparison (1 bit) of two `aw`-bit operands. -/
def Dag.cmp (d : Dag) (op : Symb.Op) (aw : Nat) (a b : Arg) : Dag × Arg := d.node { op, w := 1, aw, a, b }

def Dag.zext (d : Dag) (aw w : Nat) (a : Arg) : Dag × Arg :=
  if aw = w then (d, a) else d.node { op := .zext, w, aw, a }
def Dag.sext (d : Dag) (aw w : Nat) (a : Arg) : Dag × Arg :=
  if aw = w then (d, a) else d.node { op := .sext, w, aw, a }
def Dag.ite (d : Dag) (w : Nat) (c a b : Arg) : Dag × Arg :=
  match c with
  | .imm v => (d, if v % 2 = 1 then a else b)
  | _ => if a == b then (d, a) else d.node { op := .ite, w, a, b, c }

/-- Bits `lo .. lo + w - 1` of the `aw`-bit operand `a`. Extracts of extracts, of zero
extensions, of concatenations and of constant left shifts are taken from the operand underneath
(when the operand node has width `aw`), so the bytes of a value stored and loaded again or
shifted into place (`bf16` promotion) give back the value. `fuel` bounds the rewriting (then the
plain node). -/
def Dag.extractF (d : Dag) : Nat → Nat → Nat → Nat → Arg → Dag × Arg
  | fuel, aw, lo, w, a =>
    if lo = 0 ∧ aw = w then (d, a) else
    match fuel, a with
    | fuel + 1, .node i =>
      match d.nodes[i]? with
      | some n =>
        if n.w = aw ∧ lo + w ≤ aw then
          match n.op with
          | .extract lo0 => d.extractF fuel n.aw (lo0 + lo) w n.a
          | .zext =>
            if n.aw ≤ n.w then
              if lo + w ≤ n.aw then d.extractF fuel n.aw lo w n.a
              else if n.aw ≤ lo then (d, .imm 0)
              else d.node { op := .extract lo, w, aw, a }
            else d.node { op := .extract lo, w, aw, a }
          | .concat =>
            -- `n.a` the high `n.aw` bits, `n.b` the low `n.w - n.aw`
            if n.aw ≤ n.w then
              if lo + w ≤ n.w - n.aw then d.extractF fuel (n.w - n.aw) lo w n.b
              else if n.w - n.aw ≤ lo then d.extractF fuel n.aw (lo - (n.w - n.aw)) w n.a
              else d.node { op := .extract lo, w, aw, a }
            else d.node { op := .extract lo, w, aw, a }
          | .shl =>
            match n.b with
            | .imm k =>
              if k < n.w then
                if lo + w ≤ k then (d, .imm 0)
                else if k ≤ lo then d.extractF fuel n.w (lo - k) w n.a
                else d.node { op := .extract lo, w, aw, a }
              else d.node { op := .extract lo, w, aw, a }
            | _ => d.node { op := .extract lo, w, aw, a }
          | _ => d.node { op := .extract lo, w, aw, a }
        else d.node { op := .extract lo, w, aw, a }
      | none => d.node { op := .extract lo, w, aw, a }
    | _, _ => d.node { op := .extract lo, w, aw, a }

def Dag.extract (d : Dag) (aw lo w : Nat) (a : Arg) : Dag × Arg := d.extractF 64 aw lo w a

/-- `hi` (width `hw`) followed by `lo` (width `w - hw`); adjacent extracts of one operand are
joined, and two `ite`s on one condition become the `ite` of the joined operands. -/
def Dag.concatF (d : Dag) : Nat → Nat → Nat → Arg → Arg → Dag × Arg
  | fuel, hw, w, hi, lo =>
    match fuel, hi, lo with
    | fuel + 1, .node i, .node j =>
      match d.nodes[i]?, d.nodes[j]? with
      | some h, some l =>
        if h.w = hw ∧ l.w = w - hw ∧ hw ≤ w then
          match h.op, l.op with
          | .extract l2, .extract l1 =>
            if h.a == l.a && h.aw == l.aw && l2 == l1 + (w - hw) then
              d.extractF fuel h.aw l1 w h.a
            else d.node { op := .concat, w, aw := hw, a := hi, b := lo }
          | .ite, .ite =>
            -- bytes merged under one condition: the condition over the joined bytes
            if h.c == l.c then
              let (d, x) := d.concatF fuel hw w h.a l.a
              let (d, y) := d.concatF fuel hw w h.b l.b
              d.ite w h.c x y
            else d.node { op := .concat, w, aw := hw, a := hi, b := lo }
          | _, _ => d.node { op := .concat, w, aw := hw, a := hi, b := lo }
        else d.node { op := .concat, w, aw := hw, a := hi, b := lo }
      | _, _ => d.node { op := .concat, w, aw := hw, a := hi, b := lo }
    | _, _, _ => d.node { op := .concat, w, aw := hw, a := hi, b := lo }

def Dag.concat (d : Dag) (hw w : Nat) (hi lo : Arg) : Dag × Arg := d.concatF 1024 hw w hi lo

/-- `a` as `zext x` from `aw < w` bits. -/
def Dag.zextOf (d : Dag) (w : Nat) (a : Arg) : Option (Nat × Arg) :=
  match a with
  | .node i =>
    match d.nodes[i]? with
    | some n => if n.op = .zext ∧ n.w = w ∧ n.aw < w then some (n.aw, n.a) else none
    | none => none
  | .imm _ => none

/-- `a` as `(zext (w - k) w hi) <<< k` with `0 < k < w`. -/
def Dag.shlZextOf (d : Dag) (w : Nat) (a : Arg) : Option (Nat × Arg) :=
  match a with
  | .node i =>
    match d.nodes[i]? with
    | some n =>
      if n.op = .shl ∧ n.w = w then
        match n.b with
        | .imm k =>
          if 0 < k ∧ k < w then
            match d.zextOf w n.a with
            | some (aw, hi) => if aw = w - k then some (k, hi) else none
            | none => none
          else none
        | _ => none
      else none
    | none => none
  | .imm _ => none

/-- `a` as `x <<< k` at width `w` with `k < w`. -/
def Dag.shlImmOf (d : Dag) (w : Nat) (a : Arg) : Option (Nat × Arg) :=
  match a with
  | .node i =>
    match d.nodes[i]? with
    | some n =>
      if n.op = .shl ∧ n.w = w then
        match n.b with
        | .imm k => if k < w then some (k, n.a) else none
        | _ => none
      else none
    | none => none
  | .imm _ => none

/-- Whether `m` (at width `w`) has all bits `k .. w - 1` set (so `(x <<< k) &&& m = x <<< k`). -/
def maskCoversUpper (w k m : Nat) : Bool :=
  (m % 2 ^ w) >>> k == 2 ^ (w - k) - 1

/-- A binary operation; algebraic identities (`+ 0`, `* 1`, `* 0`, ...), disjoint bit-packing
(`(zext (w - k) w hi <<< k) | zext k w lo` and `+`, either operand order, normalizing to
`concat (w - k) w hi lo`), and left-shift upper-mask absorption (`(x <<< k) &&& m`, e.g. `bf16`
`(zext 16 32 x <<< 16) &&& 0xFFFF0000`) are simplified on construction. -/
def Dag.bin (d : Dag) (op : Symb.Op) (w : Nat) (a b : Arg) : Dag × Arg :=
  match op, a, b with
  | .add, .imm 0, x | .add, x, .imm 0 | .sub, x, .imm 0 | .or, .imm 0, x | .or, x, .imm 0
  | .xor, .imm 0, x | .xor, x, .imm 0 | .mul, .imm 1, x | .mul, x, .imm 1
  | .shl, x, .imm 0 | .lshr, x, .imm 0 | .ashr, x, .imm 0 => (d, x)
  | .mul, .imm 0, _ | .mul, _, .imm 0 | .and, .imm 0, _ | .and, _, .imm 0 => (d, .imm 0)
  | .or, _, _ | .add, _, _ =>
    match d.shlZextOf w a, d.zextOf w b with
    | some (k, hi), some (k', lo) =>
      if k = k' then d.concat (w - k) w hi lo else d.node { op, w, a, b }
    | _, _ =>
      match d.shlZextOf w b, d.zextOf w a with
      | some (k, hi), some (k', lo) =>
        if k = k' then d.concat (w - k) w hi lo else d.node { op, w, a, b }
      | _, _ => d.node { op, w, a, b }
  | .and, x, .imm m =>
    match d.shlImmOf w x with
    | some (k, _) => if maskCoversUpper w k m then (d, x) else d.node { op, w, a, b }
    | none => d.node { op, w, a, b }
  | .and, .imm m, x =>
    match d.shlImmOf w x with
    | some (k, _) => if maskCoversUpper w k m then (d, x) else d.node { op, w, a, b }
    | none => d.node { op, w, a, b }
  | _, _, _ => d.node { op, w, a, b }

def Dag.not1 (d : Dag) (a : Arg) : Dag × Arg := d.un .not 1 a
def Dag.and1 (d : Dag) (a b : Arg) : Dag × Arg :=
  match a, b with
  | .imm 1, x | x, .imm 1 => (d, x)
  | _, _ => d.bin .and 1 a b
def Dag.or1 (d : Dag) (a b : Arg) : Dag × Arg :=
  match a, b with
  | .imm 0, x | x, .imm 0 => (d, x)
  | _, _ => d.bin .or 1 a b
/-- `a → b` -/
def Dag.imp (d : Dag) (a b : Arg) : Dag × Arg :=
  let (d, na) := d.not1 a
  d.or1 na b
/-- `a` as `x + c` when it is a node of width `w` adding a constant (second or first) or
subtracting one (`x - c` is `x + (2^w - c)`). -/
def Dag.addImm (d : Dag) (w : Nat) (a : Arg) : Option (Arg × Nat) :=
  match a with
  | .node i =>
    match d.nodes[i]? with
    | some n =>
      if n.w = w then
        match n.op, n.a, n.b with
        | .add, x, .imm c => some (x, c)
        | .add, .imm c, x => some (x, c)
        | .sub, x, .imm c => some (x, 2 ^ w - c % 2 ^ w)
        | _, _, _ => none
      else none
    | none => none
  | .imm _ => none

/-- `a = j` at width `w`; `zext x = j` is `x = j` at `x`'s width (false when `j` does not fit). -/
def Dag.eqImm (d : Dag) (w : Nat) (a : Arg) (j : Nat) : Dag × Arg :=
  match d.zextOf w a with
  | some (aw, x) => if j % 2 ^ w < 2 ^ aw then d.cmp .eq aw x (.imm (j % 2 ^ w)) else (d, .imm 0)
  | none => d.cmp .eq w a (.imm j)

/-- `a = b`. Compared with a constant, `x + c = j` is `x = j - c` and `zext x = j` is `x = j`
(`eqImm`), so an index `e + c` or `zext e` compared with element numbers gives the comparisons
of `e`: a spec's `b[e + c]` and a kernel's load at `e + c` share them, whatever the widths. -/
def Dag.eq (d : Dag) (w : Nat) (a b : Arg) : Dag × Arg :=
  if a == b then (d, .imm 1) else
  match b with
  | .imm j =>
    match d.addImm w a with
    | some (x, c) => d.eqImm w x ((j + (2 ^ w - c % 2 ^ w)) % 2 ^ w)
    | none => d.eqImm w a j
  | _ => d.cmp .eq w a b

/-- The conjunction of a list of 1-bit operands. -/
def Dag.all (d : Dag) (xs : List Arg) : Dag × Arg :=
  xs.foldl (fun (d, acc) x => d.and1 acc x) (d, .imm 1)

/-- The checks the soundness proof needs of a DAG (`Prove.Sound`): every node reads only earlier
nodes and has its local shape; a node that is an input, an output or an opaque operation is a
`var` node of its width, and is only one of them. -/
def Dag.wfB (d : Dag) : Bool :=
  (List.range d.nodes.size).all fun k =>
    let n := d.nodes[k]!
    n.a.before k && n.b.before k && n.c.before k && n.shapeOK &&
    (match d.inputs.get? k, d.outputs.get? k, d.opq.get? k with
      | some _, none, none | none, some _, none => n.op == .var && n.w == 8
      | none, none, some o => n.op == .var && n.w == o.width
      | none, none, none => true
      | _, _, _ => false)

end AIRLean.Prove
