import AIRLean.Prove.Dag

/-!
# Bit-exact QF_BV encodings for scalar float operations (`V40c`)

Lowers exact scalar float operations (`fneg`, `fabs`, `fcmp`, `fminmax`, `fsat`) directly into
bit-vector DAG nodes (`Symb.Node`) matching `Sem.Float` bit for bit across all four Metal formats
(`half`, `bfloat`, `float`, `double`) and both `ftz = false` / `ftz = true`.

Soundness against `Sem.Float` is proved in `AIRLean.Prove.FloatBVSem`.
-/

namespace AIRLean.Prove.FloatBV
open AIRLean.Symb AIRLean.IR AIRLean.Sem

/-- Exact `QF_BV` encoding of `Sem.Float.fneg k a` (`a ^^^ signBit k`). -/
def fneg (d : Dag) (k : FKind) (a : Arg) : Dag × Arg :=
  d.bin .xor k.bits a (.imm (Sem.Float.signBit k).toNat)

/-- Exact `QF_BV` encoding of `Sem.Float.fabs k a` (`a &&& absMask k`). -/
def fabs (d : Dag) (k : FKind) (a : Arg) : Dag × Arg :=
  d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat)

/-- Exact `QF_BV` encoding of `Sem.Float.fz32 k ftz a`: when `ftz && k == .float`, flushes
subnormals (and zeros, preserving sign bit) via `ite (a &&& 0x7F800000 == 0) (a &&& 0x80000000) a`. -/
def fz32 (d : Dag) (k : FKind) (ftz : Bool) (a : Arg) : Dag × Arg :=
  if ftz && k == .float then
    let (d, exp) := d.bin .and 32 a (.imm 0x7F800000)
    let (d, exp0) := d.cmp .eq 32 exp (.imm 0)
    let (d, sgn) := d.bin .and 32 a (.imm 0x80000000)
    d.ite 32 exp0 sgn a
  else (d, a)

/-- Exact `QF_BV` encoding of `Sem.Float.isNaN k a` (`infBits k <u (a &&& absMask k)`). -/
def isNaN (d : Dag) (k : FKind) (a : Arg) : Dag × Arg :=
  let (d, mag) := d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat)
  d.cmp .ult k.bits (.imm (Sem.Float.infBits k).toNat) mag

/-- Width-`k.bits` total-order key for non-NaN floats (`-0 = +0`, order-isomorphic to `Sem.Float.key`):
`ite (signBit ≤u a) (signBit - (a &&& absMask)) (signBit + (a &&& absMask))`. -/
def keyBV (d : Dag) (k : FKind) (a : Arg) : Dag × Arg :=
  let w := k.bits
  let sb := (Sem.Float.signBit k).toNat
  let (d, mag) := d.bin .and w a (.imm (Sem.Float.absMask k).toNat)
  let (d, isNeg) := d.cmp .ule w (.imm sb) a
  let (d, negK) := d.bin .sub w (.imm sb) mag
  let (d, posK) := d.bin .add w (.imm sb) mag
  d.ite w isNeg negK posK

/-- Helper for the 12 ordered/unordered key-comparison predicates of `fcmp`. -/
def fcmpRel (d : Dag) (p : FCmp) (w : Nat) (un ka kb : Arg) : Dag × Arg :=
  match p with
  | .oeq => let (d, r) := d.cmp .eq w ka kb; let (d, nu) := d.not1 un; d.and1 nu r
  | .ogt => let (d, r) := d.cmp .ult w kb ka; let (d, nu) := d.not1 un; d.and1 nu r
  | .oge => let (d, r) := d.cmp .ule w kb ka; let (d, nu) := d.not1 un; d.and1 nu r
  | .olt => let (d, r) := d.cmp .ult w ka kb; let (d, nu) := d.not1 un; d.and1 nu r
  | .ole => let (d, r) := d.cmp .ule w ka kb; let (d, nu) := d.not1 un; d.and1 nu r
  | .one => let (d, eq) := d.cmp .eq w ka kb; let (d, r) := d.not1 eq; let (d, nu) := d.not1 un; d.and1 nu r
  | .ueq => let (d, r) := d.cmp .eq w ka kb; d.or1 un r
  | .ugt => let (d, r) := d.cmp .ult w kb ka; d.or1 un r
  | .uge => let (d, r) := d.cmp .ule w kb ka; d.or1 un r
  | .ult => let (d, r) := d.cmp .ult w ka kb; d.or1 un r
  | .ule => let (d, r) := d.cmp .ule w ka kb; d.or1 un r
  | .une => let (d, eq) := d.cmp .eq w ka kb; let (d, r) := d.not1 eq; d.or1 un r
  | _ => (d, .imm 0)

/-- Exact `QF_BV` encoding of `Sem.Float.fcmp p k ftz a b` (all 16 `IR.FCmp` predicates). -/
def fcmp (d : Dag) (p : FCmp) (k : FKind) (ftz : Bool) (a b : Arg) : Dag × Arg :=
  if p == .false then (d, .imm 0)
  else if p == .true then (d, .imm 1)
  else
    let (d, af) := fz32 d k ftz a
    let (d, bf) := fz32 d k ftz b
    let (d, na) := isNaN d k af
    let (d, nb) := isNaN d k bf
    let (d, un) := d.or1 na nb
    if p == .uno then (d, un)
    else if p == .ord then d.not1 un
    else
      let (d, ka) := keyBV d k af
      let (d, kb) := keyBV d k bf
      fcmpRel d p k.bits un ka kb

/-- Exact `QF_BV` encoding of `Sem.Float.minmax isMax false k ftz a b`. -/
def fminmax (d : Dag) (isMax : Bool) (k : FKind) (ftz : Bool) (a b : Arg) : Dag × Arg :=
  let w := k.bits
  let (d, na) := isNaN d k a
  let (d, nb) := isNaN d k b
  let (d, af) := fz32 d k ftz a
  let (d, bf) := fz32 d k ftz b
  let (d, ka) := keyBV d k af
  let (d, kb) := keyBV d k bf
  let (d, pickA) := if isMax then d.cmp .ult w kb ka else d.cmp .ult w ka kb
  let (d, cmpRes) := d.ite w pickA a b
  let (d, noNa) := d.ite w nb a cmpRes
  d.ite w na b noNa

/-- Exact `QF_BV` encoding of `Sem.Float.saturate k ftz x`. -/
def fsat (d : Dag) (k : FKind) (ftz : Bool) (x : Arg) : Dag × Arg :=
  let w := k.bits
  let (d, nx) := isNaN d k x
  let (d, z) := fz32 d k ftz x
  let (d, isZ) := d.cmp .eq w z (.imm 0)
  let (d, isNeg) := d.cmp .ule w (.imm (Sem.Float.signBit k).toNat) z
  let (d, le0) := d.or1 isZ isNeg
  let (d, gt1) := d.cmp .ult w (.imm (Sem.Float.one k).toNat) z
  let (d, clamped) := d.ite w gt1 (.imm (Sem.Float.one k).toNat) z
  let (d, nonNaN) := d.ite w le0 (.imm 0) clamped
  d.ite w nx (.imm 0) nonNaN

/-- Drop-in replacement for `Dag.opaque` that lowers exact scalar float operations (`fneg`, `fabs`,
`fcmp`, `fminmax`, `fsat`) into bit-vector DAG nodes and delegates all other `Opq` constructors to
`Dag.opaque`. -/
def opq (d : Dag) (o : Opq) (a : Arg) (b : Arg := .imm 0) (c : Arg := .imm 0) : Dag × Arg :=
  match o with
  | .fneg k => fneg d k a
  | .fabs k => fabs d k a
  | .fcmp p k ftz => fcmp d p k ftz a b
  | .fminmax isMax k ftz => fminmax d isMax k ftz a b
  | .fsat k ftz => fsat d k ftz a
  | _ => d.opaque o a b c

end AIRLean.Prove.FloatBV
