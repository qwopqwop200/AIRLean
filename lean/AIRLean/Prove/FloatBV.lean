import AIRLean.Prove.Dag

/-!
# Bit-exact QF_BV encodings for scalar float operations (`V40c` / Wave 2C)

Lowers exact scalar float operations (`fneg`, `fabs`, `fflush`, `fcmp`, `fminmax`, `fsat`,
`fclamp`, `fmax3`, `fmedian3`, `fpick`, `fstep`, `bf16ToF32`, `f32ToBf16`) directly into
bit-vector DAG nodes (`Symb.Node`) matching `Sem.Float` / `Sem.Group.fpick` bit for bit across all
four Metal formats (`half`, `bfloat`, `float`, `double`) and both `ftz = false` / `ftz = true`.

Soundness against `Sem.Float` and `Sem.Group.fpick` is proved in `AIRLean.Prove.FloatBVSem`.
-/

namespace AIRLean.Prove.FloatBV
open AIRLean.Symb AIRLean.IR AIRLean.Sem

/-- Exact `QF_BV` encoding of `Sem.Float.fneg k a` (`a ^^^ signBit k`). -/
def fneg (d : Dag) (k : FKind) (a : Arg) : Dag × Arg :=
  d.bin .xor k.bits a (.imm (Sem.Float.signBit k).toNat)

/-- Exact `QF_BV` encoding of `Sem.Float.fabs k a` (`a &&& absMask k`). -/
def fabs (d : Dag) (k : FKind) (a : Arg) : Dag × Arg :=
  d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat)

/-- Exact `QF_BV` encoding of `Sem.Float.flush k a`: flushes subnormals (and zeros, preserving
the sign bit) via `ite (a &&& infBits k == 0) (a &&& signBit k) a` across all 4 `FKind`s. -/
def fflush (d : Dag) (k : FKind) (a : Arg) : Dag × Arg :=
  let w := k.bits
  let (d, exp) := d.bin .and w a (.imm (Sem.Float.infBits k).toNat)
  let (d, exp0) := d.cmp .eq w exp (.imm 0)
  let (d, sgn) := d.bin .and w a (.imm (Sem.Float.signBit k).toNat)
  d.ite w exp0 sgn a

/-- Exact `QF_BV` encoding of `Sem.Float.fz32 k ftz a`: when `ftz && k == .float`, flushes
subnormals (and zeros, preserving sign bit) via `fflush d .float a`. -/
def fz32 (d : Dag) (k : FKind) (ftz : Bool) (a : Arg) : Dag × Arg :=
  if ftz && k == .float then fflush d .float a else (d, a)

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

/-- Exact `QF_BV` encoding of `Sem.Float.minmax isMax tieFirst k ftz a b`. -/
def fminmaxAux (d : Dag) (isMax tieFirst : Bool) (k : FKind) (ftz : Bool) (a b : Arg) : Dag × Arg :=
  let w := k.bits
  let (d, na) := isNaN d k a
  let (d, nb) := isNaN d k b
  let (d, af) := fz32 d k ftz a
  let (d, bf) := fz32 d k ftz b
  let (d, ka) := keyBV d k af
  let (d, kb) := keyBV d k bf
  let op : Symb.Op := if tieFirst then .ule else .ult
  let (d, pickA) := if isMax then d.cmp op w kb ka else d.cmp op w ka kb
  let (d, cmpRes) := d.ite w pickA a b
  let (d, noNa) := d.ite w nb a cmpRes
  d.ite w na b noNa

/-- Exact `QF_BV` encoding of `Sem.Float.minmax isMax false k ftz a b`. -/
def fminmax (d : Dag) (isMax : Bool) (k : FKind) (ftz : Bool) (a b : Arg) : Dag × Arg :=
  fminmaxAux d isMax false k ftz a b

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

/-- Exact `QF_BV` encoding of `Sem.Float.clamp k ftz x lo hi` (`fmin(fmax(x, lo), hi)`). -/
def fclamp (d : Dag) (k : FKind) (ftz : Bool) (x lo hi : Arg) : Dag × Arg :=
  let (d, m) := fminmax d true k ftz x lo
  fminmax d false k ftz m hi

/-- Exact `QF_BV` encoding of `Sem.Float.fmax3 isMax k ftz a b c`. -/
def fmax3 (d : Dag) (isMax : Bool) (k : FKind) (ftz : Bool) (a b c : Arg) : Dag × Arg :=
  let (d, ab) := fminmax d isMax k ftz a b
  fminmax d isMax k ftz ab c

/-- Exact `QF_BV` encoding of `Sem.Float.fmedian3 k ftz a b c`:
`minmax false true (minmax true false a b) (minmax true true (minmax false false a b) c)`. -/
def fmedian3 (d : Dag) (k : FKind) (ftz : Bool) (a b c : Arg) : Dag × Arg :=
  let (d, hiAB) := fminmaxAux d true false k ftz a b
  let (d, loAB) := fminmaxAux d false false k ftz a b
  let (d, mid) := fminmaxAux d true true k ftz loAB c
  fminmaxAux d false true k ftz hiAB mid

/-- Exact `QF_BV` encoding of `Sem.Group.fpick isMax fz k a b`: NaN loses (both NaN gives
`qnan k`), compared after `flush k` when `fz`, first operand wins ties, returned unflushed. -/
def fpick (d : Dag) (isMax fz : Bool) (k : FKind) (a b : Arg) : Dag × Arg :=
  let w := k.bits
  let (d, na) := isNaN d k a
  let (d, nb) := isNaN d k b
  let (d, af) := if fz then fflush d k a else (d, a)
  let (d, bf) := if fz then fflush d k b else (d, b)
  let (d, ka) := keyBV d k af
  let (d, kb) := keyBV d k bf
  let (d, pickB) := if isMax then d.cmp .ult w ka kb else d.cmp .ult w kb ka
  let (d, cmpRes) := d.ite w pickB b a
  let (d, noNa) := d.ite w nb a cmpRes
  let (d, aNa) := d.ite w nb (.imm (Sem.Float.qnan k).toNat) b
  d.ite w na aNa noNa

/-- Exact `QF_BV` encoding of `Sem.Float.step k ftz edge x`: `0` when `x < edge`, else `1`
(including NaN). -/
def fstep (d : Dag) (k : FKind) (ftz : Bool) (edge x : Arg) : Dag × Arg :=
  let (d, lt) := fcmp d .olt k ftz x edge
  d.ite k.bits lt (.imm 0) (.imm (Sem.Float.one k).toNat)

/-- Exact `QF_BV` encoding of `Sem.Float.fpext .bfloat .float ftz a` (and `mmaCvtF32 .bfloat`):
NaN canonicalizes to `qnan .float` (`0x7FC00000`), every non-NaN bit pattern shifts left by 16
bits (`concat a 0#16`), preserving ±0, subnormals, normals, and ±Inf. -/
def bf16ToF32 (d : Dag) (_ftz : Bool) (a : Arg) : Dag × Arg :=
  let (d, na) := isNaN d .bfloat a
  let (d, ext) := d.concat 16 32 a (.imm 0)
  d.ite 32 na (.imm (Sem.Float.qnan .float).toNat) ext

/-- Exact `QF_BV` encoding of `Sem.Float.fptrunc .float .bfloat ftz a` (and `mmaCvtBf`):
NaN canonicalizes to `qnan .bfloat` (`0x7FC0`), zero and fp32 subnormals (`exp == 0`) map to
signed zero via `roundBf`, and normals / ±Inf round to nearest-even via
`((a + (0x7FFF + ((a >>> 16) &&& 1))) >>> 16)`. -/
def f32ToBf16 (d : Dag) (_ftz : Bool) (a : Arg) : Dag × Arg :=
  let (d, na) := isNaN d .float a
  let (d, exp) := d.bin .and 32 a (.imm 0x7F800000)
  let (d, exp0) := d.cmp .eq 32 exp (.imm 0)
  let (d, lsb1) := d.extract 32 16 1 a
  let (d, rb) := d.ite 32 lsb1 (.imm 0x8000) (.imm 0x7FFF)
  let (d, sum) := d.bin .add 32 a rb
  let (d, rne16) := d.extract 32 16 16 sum
  let (d, sgn1) := d.extract 32 31 1 a
  let (d, sgn16) := d.ite 16 sgn1 (.imm 0x8000) (.imm 0)
  let (d, nonNaN) := d.ite 16 exp0 sgn16 rne16
  d.ite 16 na (.imm (Sem.Float.qnan .bfloat).toNat) nonNaN

/-- Drop-in replacement for `Dag.opaque` that lowers exact scalar float operations (`fneg`, `fabs`,
`fflush`, `fcmp`, `fminmax`, `fsat`, `fclamp`, `fmax3`, `fmedian3`, `fpick`, `fstep`,
`bf16ToF32`, `f32ToBf16`) into bit-vector DAG nodes and delegates all other `Opq` constructors to
`Dag.opaque`. -/
def opq (d : Dag) (o : Opq) (a : Arg) (b : Arg := .imm 0) (c : Arg := .imm 0) : Dag × Arg :=
  match o with
  | .fneg k => fneg d k a
  | .fabs k => fabs d k a
  | .fflush k => fflush d k a
  | .fcmp p k ftz => fcmp d p k ftz a b
  | .fminmax isMax k ftz => fminmax d isMax k ftz a b
  | .fsat k ftz => fsat d k ftz a
  | .fclamp k ftz => fclamp d k ftz a b c
  | .fmax3 isMax k ftz => fmax3 d isMax k ftz a b c
  | .fmedian3 k ftz => fmedian3 d k ftz a b c
  | .fpick isMax fz k => fpick d isMax fz k a b
  | .fstep k ftz => fstep d k ftz a b
  | .fpext k ko ftz =>
    if k == .bfloat && ko == .float then bf16ToF32 d ftz a else d.opaque o a b c
  | .fconvert k ko ftz =>
    if k == .bfloat && ko == .float then
      let (d, r) := bf16ToF32 d ftz a
      fz32 d .float ftz r
    else if k == .float && ko == .bfloat then f32ToBf16 d ftz a
    else d.opaque o a b c
  | .fptrunc k ko ftz =>
    if k == .bfloat && ko == .float then
      let (d, r) := bf16ToF32 d ftz a
      fz32 d .float ftz r
    else if k == .float && ko == .bfloat then f32ToBf16 d ftz a
    else d.opaque o a b c
  | .mmaCvtF32 k =>
    if k == .bfloat then bf16ToF32 d false a else d.opaque o a b c
  | .mmaCvtBf => f32ToBf16 d false a
  | _ => d.opaque o a b c

end AIRLean.Prove.FloatBV
