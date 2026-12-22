import AIRLean.Sem.Float
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Shadow

/-!
# Metal 4.1 / macOS 27 packed numeric formats (FP8 E4M3, FP8 E5M2, FP4 E2M1, UE8M0)

Bit-exact decode and encode of Apple Metal 4.1 (`-std=metal4.1`, `<metal_packed_numeric>`)
OCP microscaling / FP8 / FP4 packed numeric formats as measured on Apple M4 Pro:
- `metal_fp8_e4m3_format` (OCP E4M3FN: bias 7, no Inf, `0x7f`/`0xff` = NaN, max finite ±448.0)
- `metal_fp8_e5m2_format` (OCP E5M2: bias 15, `0x7c`/`0xfc` = ±Inf, `0x7d..0x7f`/`0xfd..0xff` = NaN)
- `metal_fp4_e2m1_format` (OCP E2M1: 4-bit nibbles, low nibble = even lane, high nibble = odd lane)
- `metal_fp8_ue8m0_format` (OCP UE8M0 unsigned exponent-only scale: `0xff` = NaN, `e < 255` = `2^(e-127)`)
-/

namespace AIRLean.Sem.PackedFloat

open AIRLean.IR
open AIRLean.Sem.Shadow (Sh)

/-- Canonical quiet NaN bit pattern in IEEE 754 binary32. -/
def qnan32 : UInt64 := 0x7fc00000

/-- Leading-zero count of a nonzero 3-bit value (1..7). -/
@[inline] def clz3 (m : Nat) : Nat :=
  if m ≥ 4 then 0 else if m ≥ 2 then 1 else 2

/-- Decode one OCP FP8 E4M3FN byte to an IEEE 754 binary32 bit pattern (`UInt64`, low 32 bits). -/
def fp8E4M3ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat
  let sign : UInt64 := UInt64.ofNat ((v >>> 7) <<< 31)
  let exp := (v >>> 3) &&& 0xF
  let mant := v &&& 0x7
  if exp == 0xF && mant == 0x7 then
    qnan32
  else if exp == 0 then
    if mant == 0 then
      sign
    else
      -- Subnormal: mant * 2^-9, normalize so implicit 1 sits at bit 3
      let shift := clz3 mant + 1
      let normExp := 127 - 9 + (3 - shift)
      let normMant := (mant <<< shift) &&& 0x7
      sign ||| (UInt64.ofNat normExp <<< 23) ||| (UInt64.ofNat normMant <<< 20)
  else
    -- Normal: (1 + mant/8) * 2^(exp - 7)
    let f32Exp := exp + (127 - 7)
    sign ||| (UInt64.ofNat f32Exp <<< 23) ||| (UInt64.ofNat mant <<< 20)

/-- Decode one OCP FP8 E5M2 byte to an IEEE 754 binary32 bit pattern (`UInt64`, low 32 bits). -/
def fp8E5M2ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat
  let sign : UInt64 := UInt64.ofNat ((v >>> 7) <<< 31)
  let exp := (v >>> 2) &&& 0x1F
  let mant := v &&& 0x3
  if exp == 0x1F then
    if mant == 0 then
      sign ||| 0x7f800000
    else
      qnan32
  else if exp == 0 then
    if mant == 0 then
      sign
    else
      -- Subnormal: mant * 2^-16
      let shift := if mant ≥ 2 then 1 else 2
      let normExp := 127 - 16 + (2 - shift)
      let normMant := (mant <<< shift) &&& 0x3
      sign ||| (UInt64.ofNat normExp <<< 23) ||| (UInt64.ofNat normMant <<< 21)
  else
    let f32Exp := exp + (127 - 15)
    sign ||| (UInt64.ofNat f32Exp <<< 23) ||| (UInt64.ofNat mant <<< 21)

/-- Decode one 4-bit OCP FP4 E2M1 nibble (`0..15`) to an IEEE 754 binary32 bit pattern. -/
def fp4E2M1ToF32 (nib : UInt8) : UInt64 :=
  let v := nib.toNat &&& 0xF
  let sign : UInt64 := UInt64.ofNat ((v >>> 3) <<< 31)
  let mag : UInt64 := match v &&& 0x7 with
    | 0 => 0x00000000 -- 0.0
    | 1 => 0x3f000000 -- 0.5
    | 2 => 0x3f800000 -- 1.0
    | 3 => 0x3fc00000 -- 1.5
    | 4 => 0x40000000 -- 2.0
    | 5 => 0x40400000 -- 3.0
    | 6 => 0x40800000 -- 4.0
    | _ => 0x40c00000 -- 6.0
  sign ||| mag

/-- Decode one OCP FP8 UE8M0 scale byte to an IEEE 754 binary32 bit pattern. -/
def fp8UE8M0ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat
  if v == 0xFF then qnan32
  else if v == 0 then 0x00400000 -- 2^-127 (binary32 subnormal)
  else UInt64.ofNat v <<< 23

/-- Encode an IEEE 754 binary32 bit pattern into OCP FP8 UE8M0 scale (`0xFF` = NaN, else exponent). -/
def f32ToFp8UE8M0 (bits : UInt64) : UInt8 :=
  let u := bits.toNat &&& 0xFFFFFFFF
  let exp := (u >>> 23) &&& 0xFF
  let mant := u &&& 0x7FFFFF
  if exp == 0xFF && mant != 0 then 0xFF
  else if exp == 0xFF then 0xFE
  else UInt8.ofNat exp

/-- Round-to-nearest-even (`rm == 0`) or round-toward-zero (`rm == 1`) helper for a
non-negative binary32 magnitude split into quotient `q` and remainder bits `rem` of width `rshift`. -/
@[inline] def roundInc (rm : Nat) (q rem half : Nat) : Nat :=
  if rm == 0 then
    -- RNE: round up if strictly above half, or exact tie and q is odd
    if rem > half || (rem == half && (q &&& 1) == 1) then 1 else 0
  else
    0

/-- Encode an IEEE 754 binary32 bit pattern into OCP FP8 E4M3FN (`rm`: 0=RNE, 1=RTZ; `sm`: 1=sat). -/
def f32ToFp8E4M3 (bits : UInt64) (rm : Nat := 0) (_sm : Nat := 1) : UInt8 :=
  let u := bits.toNat &&& 0xFFFFFFFF
  let sign := (u >>> 31) <<< 7
  let exp := (u >>> 23) &&& 0xFF
  let mant := u &&& 0x7FFFFF
  if exp == 0xFF && mant != 0 then
    0x7F -- NaN
  else if exp == 0xFF then
    UInt8.ofNat (sign ||| 0x7E) -- ±Inf saturates to ±448.0
  else if exp == 0 && mant == 0 then
    UInt8.ofNat sign -- ±0.0
  else
    -- Normal or subnormal f32.
    -- Minimum representable E4M3 normal is 2^-6 (f32 exp 121).
    -- Minimum subnormal is 2^-9 (f32 exp 118).
    -- Half of min subnormal is 2^-10 (f32 exp 117, mant 0).
    let sig := if exp == 0 then mant else (1 <<< 23) ||| mant
    let effExp : Int := if exp == 0 then -126 else (exp : Int) - 127
    if effExp > 8 then
      UInt8.ofNat (sign ||| 0x7E) -- > 448 saturates
    else if effExp ≥ -6 then
      -- Normal E4M3 region: e4 = effExp + 7 in [1..15], keep top 3 mantissa bits (shift right by 20)
      let e4 := (effExp + 7).toNat
      let q := (sig >>> 20) &&& 0x7
      let rem := sig &&& ((1 <<< 20) - 1)
      let inc := roundInc rm q rem (1 <<< 19)
      let raw := (e4 <<< 3) + q + inc
      -- Max finite E4M3 magnitude is 0x7E (exp=15, mant=6 -> 448.0)
      if raw ≥ 0x7F then UInt8.ofNat (sign ||| 0x7E)
      else UInt8.ofNat (sign ||| raw)
    else if effExp ≥ -10 then
      -- Subnormal E4M3 region: unit is 2^-9, so shift sig (representing sig * 2^(effExp - 23))
      -- right by (-9) - (effExp - 23) = 14 - effExp in [21..24]
      let sh := (14 - effExp).toNat
      let q := sig >>> sh
      let rem := sig &&& ((1 <<< sh) - 1)
      let inc := roundInc rm q rem (1 <<< (sh - 1))
      let raw := q + inc
      UInt8.ofNat (sign ||| raw)
    else
      UInt8.ofNat sign

/-- Encode an IEEE 754 binary32 bit pattern into OCP FP8 E5M2 (`rm`: 0=RNE, 1=RTZ; `sm`: 0=none, 1=sat). -/
def f32ToFp8E5M2 (bits : UInt64) (rm : Nat := 0) (sm : Nat := 0) : UInt8 :=
  let u := bits.toNat &&& 0xFFFFFFFF
  let sign := (u >>> 31) <<< 7
  let exp := (u >>> 23) &&& 0xFF
  let mant := u &&& 0x7FFFFF
  let ovf := if sm != 0 then 0x7B else 0x7C
  if exp == 0xFF && mant != 0 then
    0x7E -- canonical Metal FP8 E5M2 NaN
  else if exp == 0xFF then
    UInt8.ofNat (sign ||| ovf)
  else if exp == 0 && mant == 0 then
    UInt8.ofNat sign
  else
    let sig := if exp == 0 then mant else (1 <<< 23) ||| mant
    let effExp : Int := if exp == 0 then -126 else (exp : Int) - 127
    if effExp > 15 then
      UInt8.ofNat (sign ||| ovf)
    else if effExp ≥ -14 then
      let e5 := (effExp + 15).toNat
      let q := (sig >>> 21) &&& 0x3
      let rem := sig &&& ((1 <<< 21) - 1)
      let inc := roundInc rm q rem (1 <<< 20)
      let raw := (e5 <<< 2) + q + inc
      if raw ≥ 0x7C then UInt8.ofNat (sign ||| ovf)
      else UInt8.ofNat (sign ||| raw)
    else if effExp ≥ -17 then
      -- Subnormal E5M2 region: unit is 2^-16, shift by (-16) - (effExp - 23) = 7 - effExp in [22..24]
      let sh := (7 - effExp).toNat
      let q := sig >>> sh
      let rem := sig &&& ((1 <<< sh) - 1)
      let inc := roundInc rm q rem (1 <<< (sh - 1))
      let raw := q + inc
      UInt8.ofNat (sign ||| raw)
    else
      UInt8.ofNat sign

/-- Encode an IEEE 754 binary32 bit pattern into a 4-bit OCP FP4 E2M1 nibble (`0..15`). -/
def f32ToFp4E2M1 (bits : UInt64) (rm : Nat := 0) (_sm : Nat := 1) : UInt8 :=
  let u := bits.toNat &&& 0xFFFFFFFF
  let sign := (u >>> 31) <<< 3
  let exp := (u >>> 23) &&& 0xFF
  let mant := u &&& 0x7FFFFF
  if exp == 0xFF && mant != 0 then
    0 -- Metal packs NaN to 0 in FP4 E2M1 (measured on M4 Pro)
  else if exp == 0xFF then
    UInt8.ofNat (sign ||| 0x7)
  else if exp == 0 && mant == 0 then
    UInt8.ofNat sign
  else
    let absBits := u &&& 0x7FFFFFFF
    -- Thresholds for exact RNE (`rm == 0`) or RTZ (`rm != 0`) across the 8 non-negative E2M1 values:
    -- 0 (0.0), 1 (0.5), 2 (1.0), 3 (1.5), 4 (2.0), 5 (3.0), 6 (4.0), 7 (6.0).
    -- Ties at: 0.25 (0x3e800000 -> even 0), 0.75 (0x3f400000 -> even 2), 1.25 (0x3fa00000 -> even 2),
    -- 1.75 (0x3fe00000 -> even 4), 2.5 (0x40200000 -> even 4), 3.5 (0x40600000 -> even 6),
    -- 5.0 (0x40a00000 -> even 6).
    let mag : Nat :=
      if rm == 0 then
        if absBits ≤ 0x3e800000 then 0
        else if absBits < 0x3f400000 then 1
        else if absBits ≤ 0x3fa00000 then 2
        else if absBits < 0x3fe00000 then 3
        else if absBits ≤ 0x40200000 then 4
        else if absBits < 0x40600000 then 5
        else if absBits ≤ 0x40a00000 then 6
        else 7
      else
        if absBits < 0x3f000000 then 0
        else if absBits < 0x3f800000 then 1
        else if absBits < 0x3fc00000 then 2
        else if absBits < 0x40000000 then 3
        else if absBits < 0x40400000 then 4
        else if absBits < 0x40800000 then 5
        else if absBits < 0x40c00000 then 6
        else 7
    UInt8.ofNat (sign ||| mag)

/-! ## AIR intrinsic evaluation (`air.unpack.f.pn*`, `air.pack.f.pn*`) -/

/-- True when `name` is an OCP packed-float intrinsic (`air.pack.f.pn*` or `air.unpack.f.pn*`). -/
def isPackedNumeric (name : String) : Bool :=
  name.startsWith "air.pack.f.pn" || name.startsWith "air.unpack.f.pn"

inductive PackedFmt where
  | e4m3 | e5m2 | ue8m0 | e2m1
  deriving BEq, Repr

/-- Parse `pn<N><fmt>` token from `air.unpack.f.pn4e4m3.f.v4f32` or `air.pack.f.pn8e2m1.f.v8f32`. -/
def parsePackedToken (tok : String) : Option (Nat × PackedFmt) := do
  if !tok.startsWith "pn" then none
  let rest := (tok.drop 2).toString
  if rest.endsWith "e4m3" then
    let n ← ((rest.dropEnd 4).toString).toNat?
    some (n, .e4m3)
  else if rest.endsWith "e5m2" then
    let n ← ((rest.dropEnd 4).toString).toNat?
    some (n, .e5m2)
  else if rest.endsWith "ue8m0" then
    let n ← ((rest.dropEnd 5).toString).toNat?
    some (n, .ue8m0)
  else if rest.endsWith "e2m1" then
    let n ← ((rest.dropEnd 4).toString).toNat?
    some (n, .e2m1)
  else none

/-- Parse `(isPack, n, fmt)` from an `air.pack.f.pn*` or `air.unpack.f.pn*` intrinsic name. -/
def packedOpInfo? (name : String) : Option (Bool × Nat × PackedFmt) :=
  match name.splitOn "." with
  | ["air", op, "f", ptok, "f", _] =>
    if op == "pack" || op == "unpack" then
      (parsePackedToken ptok).map fun (n, fmt) => (op == "pack", n, fmt)
    else none
  | _ => none

/-- Decode packed FP8/FP4 bytes (as `<K x i8>`) into binary32 `Val.flt .float` lanes. -/
def decodePackedVal? (fmt : PackedFmt) (v : Val) : Option (Array Val) := do
  let bs ← match v with
    | .vec xs =>
      xs.foldlM (fun acc x => match x with
        | .int 8 b => some (acc.push (UInt8.ofNat (b.toNat &&& 0xFF)))
        | _ => none) #[]
    | .int 8 b => some #[UInt8.ofNat (b.toNat &&& 0xFF)]
    | _ => none
  match fmt with
  | .e4m3 => some (bs.map fun b => .flt .float (fp8E4M3ToF32 b))
  | .e5m2 => some (bs.map fun b => .flt .float (fp8E5M2ToF32 b))
  | .ue8m0 => some (bs.map fun b => .flt .float (fp8UE8M0ToF32 b))
  | .e2m1 =>
    some (bs.foldl (fun acc b =>
      acc.push (.flt .float (fp4E2M1ToF32 (b &&& 0xF)))
        |>.push (.flt .float (fp4E2M1ToF32 (b >>> 4)))) #[])

/-- Parse destination/source float kind from suffix like `v4f32`, `v8f16`, `v4bf16`. -/
def parseFKindSuffix (tok : String) : Option FKind :=
  if tok.endsWith "bf16" then some .bfloat
  else if tok.endsWith "f16" then some .half
  else if tok.endsWith "f32" then some .float
  else none

/-- Convert an f32 bit pattern to target `FKind`. -/
@[inline] def fromF32 (fk : FKind) (x : UInt64) : Val :=
  match fk with
  | .float => .flt .float x
  | k => .flt k (Float.cvtR .float k (Float.roundE k) x)

/-- Convert a float `Val` to an f32 bit pattern (`none` if non-float). -/
@[inline] def toF32? : Val → Option UInt64
  | .flt .float b => some b
  | .flt .bfloat b => some (b <<< 16)
  | .flt k b => some (Float.cvtR k .float (Float.roundE .float) b)
  | _ => none

/-- Extract bytes from an integer vector (`<K x i8>`). -/
def bytesOfVal? : Val → Option (Array UInt8)
  | .vec xs =>
    xs.foldlM (fun acc v => match v with
      | .int 8 b => some (acc.push (UInt8.ofNat (b.toNat &&& 0xFF)))
      | _ => none) #[]
  | _ => none

/-- Evaluate `air.unpack.f.pn<N><fmt>.f.<vNfK>` and `air.pack.f.pn<N><fmt>.f.<vNfK>`.
Returns `none` if the call is not one of the modeled packed numeric intrinsics. -/
def evalPackUnpack (name : String) (args : Array Val) (shs : Array Sh) : Option (Val × Sh) := do
  let parts := name.splitOn "."
  match parts with
  | ["air", "unpack", "f", ptok, "f", ftok] =>
    if args.size != 1 then none
    let (n, fmt) ← parsePackedToken ptok
    let fk ← parseFKindSuffix ftok
    let bs ← bytesOfVal? args[0]!
    let sh := shs.getD 0 {}
    let vals : Option (Array Val) := match fmt with
      | .e4m3 =>
        if bs.size != n then none
        else some (bs.map fun b => fromF32 fk (fp8E4M3ToF32 b))
      | .e5m2 =>
        if bs.size != n then none
        else some (bs.map fun b => fromF32 fk (fp8E5M2ToF32 b))
      | .ue8m0 =>
        if bs.size != n then none
        else some (bs.map fun b => fromF32 fk (fp8UE8M0ToF32 b))
      | .e2m1 =>
        if bs.size * 2 != n then none
        else
          let out := bs.foldl (fun acc b =>
            let lo := fp4E2M1ToF32 (b &&& 0xF)
            let hi := fp4E2M1ToF32 (b >>> 4)
            acc.push (fromF32 fk lo) |>.push (fromF32 fk hi)) #[]
          some out
    let vs ← vals
    some (.vec vs, sh)
  | ["air", "pack", "f", ptok, "f", _ftok] =>
    if args.size != 3 then none
    let (n, fmt) ← parsePackedToken ptok
    let .vec xs := args[0]! | none
    if xs.size != n then none
    let .int _ rm64 := args[1]! | none
    let .int _ sm64 := args[2]! | none
    let rm := rm64.toNat &&& 0xFF
    let sm := sm64.toNat &&& 0xFF
    if rm > 1 || sm > 1 then none
    if (fmt == .e4m3 || fmt == .e2m1) && sm != 1 then none
    let f32s ← xs.mapM toF32?
    let sh := (shs.getD 0 {}).join ((shs.getD 1 {}).join (shs.getD 2 {}))
    let outBytes : Option (Array Val) := match fmt with
      | .e4m3 => some (f32s.map fun u => .int 8 (UInt64.ofNat (f32ToFp8E4M3 u rm sm).toNat))
      | .e5m2 => some (f32s.map fun u => .int 8 (UInt64.ofNat (f32ToFp8E5M2 u rm sm).toNat))
      | .ue8m0 => none
      | .e2m1 =>
        if n % 2 != 0 then none
        else some <| Id.run do
          let mut out : Array Val := #[]
          for i in [0:n / 2] do
            let lo := f32ToFp4E2M1 f32s[2 * i]! rm sm
            let hi := f32ToFp4E2M1 f32s[2 * i + 1]! rm sm
            let byte := (lo.toNat &&& 0xF) ||| ((hi.toNat &&& 0xF) <<< 4)
            out := out.push (.int 8 (UInt64.ofNat byte))
          return out
    let bs ← outBytes
    some (.vec bs, sh)
  | _ => none

/-! ## Soundness & round-trip theorems -/

/-- Every 4-bit FP4 E2M1 nibble round-trips exactly through f32 decode + RNE encode. -/
theorem fp4E2M1_roundtrip :
    ∀ n : Fin 16, f32ToFp4E2M1 (fp4E2M1ToF32 (UInt8.ofNat n.val)) 0 1 = UInt8.ofNat n.val := by
  decide

private def checkTree : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | d + 1, base, p => checkTree d base p && checkTree d (base + 2 ^ d) p

private theorem checkTree_spec : ∀ {d base : Nat} {p : Nat → Bool},
    checkTree d base p = true → ∀ k, base ≤ k → k < base + 2 ^ d → p k = true
  | 0, base, p, h, k, hlo, hhi => by
    have hk : k = base := by omega
    subst hk; exact h
  | d + 1, base, p, h, k, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : k < base + 2 ^ d
    · exact checkTree_spec h.1 k hlo hlt
    · have hhi' : k < (base + 2 ^ d) + 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
        omega
      exact checkTree_spec h.2 k (by omega) hhi'

/-- Every finite FP8 E4M3FN byte (`b & 0x7f != 0x7f`) round-trips exactly through f32 decode + RNE encode. -/
theorem fp8E4M3_finite_roundtrip :
    ∀ b : Fin 256, (b.val &&& 0x7F) ≠ 0x7F →
      f32ToFp8E4M3 (fp8E4M3ToF32 (UInt8.ofNat b.val)) 0 1 = UInt8.ofNat b.val := by
  have hall : checkTree 8 0 (fun k =>
      decide ((k &&& 0x7F) = 0x7F) || (f32ToFp8E4M3 (fp8E4M3ToF32 (UInt8.ofNat k)) 0 1 == UInt8.ofNat k)) = true := by
    decide
  intro b hb
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.resolve_left hb

/-- Every non-NaN FP8 E5M2 byte round-trips exactly through f32 decode + RNE non-saturating encode. -/
theorem fp8E5M2_nonnan_roundtrip :
    ∀ b : Fin 256, ((b.val &&& 0x7C) ≠ 0x7C ∨ (b.val &&& 0x03) = 0) →
      f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat b.val)) 0 0 = UInt8.ofNat b.val := by
  have hall : checkTree 8 0 (fun k =>
      !(decide ((k &&& 0x7C) ≠ 0x7C ∨ (k &&& 0x03) = 0)) ||
        (f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat k)) 0 0 == UInt8.ofNat k)) = true := by
    decide
  intro b hb
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
  exact h.resolve_left (fun hc => hc hb)

/-- Every non-NaN UE8M0 scale byte (`b < 255`) decodes to a non-NaN binary32 value. -/
theorem fp8UE8M0_nonnan :
    ∀ b : Fin 255, Float.isNaN .float (fp8UE8M0ToF32 (UInt8.ofNat b.val)) = false := by
  have hall : checkTree 8 0 (fun k =>
      decide (k ≥ 255) || !Float.isNaN .float (fp8UE8M0ToF32 (UInt8.ofNat k))) = true := by
    decide
  intro b
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by have := b.isLt; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h.resolve_left (by have := b.isLt; omega)

/-- Every 4-bit FP4 E2M1 nibble round-trips exactly through f32 decode + RTZ (`rm = 1`) encode. -/
theorem fp4E2M1_rtz_roundtrip :
    ∀ n : Fin 16, f32ToFp4E2M1 (fp4E2M1ToF32 (UInt8.ofNat n.val)) 1 1 = UInt8.ofNat n.val := by
  decide

/-- Every finite FP8 E4M3FN byte (`b & 0x7f != 0x7f`) round-trips exactly through f32 decode + RTZ (`rm = 1`) encode. -/
theorem fp8E4M3_finite_rtz_roundtrip :
    ∀ b : Fin 256, (b.val &&& 0x7F) ≠ 0x7F →
      f32ToFp8E4M3 (fp8E4M3ToF32 (UInt8.ofNat b.val)) 1 1 = UInt8.ofNat b.val := by
  have hall : checkTree 8 0 (fun k =>
      decide ((k &&& 0x7F) = 0x7F) || (f32ToFp8E4M3 (fp8E4M3ToF32 (UInt8.ofNat k)) 1 1 == UInt8.ofNat k)) = true := by
    decide
  intro b hb
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.resolve_left hb

/-- Every non-NaN FP8 E5M2 byte round-trips exactly through f32 decode + RTZ (`rm = 1`, `sm = 0`) encode. -/
theorem fp8E5M2_nonnan_rtz_roundtrip :
    ∀ b : Fin 256, ((b.val &&& 0x7C) ≠ 0x7C ∨ (b.val &&& 0x03) = 0) →
      f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat b.val)) 1 0 = UInt8.ofNat b.val := by
  have hall : checkTree 8 0 (fun k =>
      !(decide ((k &&& 0x7C) ≠ 0x7C ∨ (k &&& 0x03) = 0)) ||
        (f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat k)) 1 0 == UInt8.ofNat k)) = true := by
    decide
  intro b hb
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
  exact h.resolve_left (fun hc => hc hb)

/-- Every finite FP8 E5M2 byte (`b & 0x7c != 0x7c`) round-trips exactly under saturating (`sm = 1`)
encode for both RNE (`rm = 0`) and RTZ (`rm = 1`). -/
theorem fp8E5M2_finite_sat_roundtrip :
    ∀ (rm : Fin 2) (b : Fin 256), (b.val &&& 0x7C) ≠ 0x7C →
      f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat b.val)) rm.val 1 = UInt8.ofNat b.val := by
  have h0 : checkTree 8 0 (fun k =>
      decide ((k &&& 0x7C) = 0x7C) || (f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat k)) 0 1 == UInt8.ofNat k)) = true := by
    decide
  have h1 : checkTree 8 0 (fun k =>
      decide ((k &&& 0x7C) = 0x7C) || (f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat k)) 1 1 == UInt8.ofNat k)) = true := by
    decide
  intro rm b hb
  rcases rm with ⟨v, hv⟩
  have hcase : v = 0 ∨ v = 1 := by omega
  rcases hcase with rfl | rfl
  · have h := checkTree_spec h0 b.val (Nat.zero_le _) (by simp [b.isLt])
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h.resolve_left hb
  · have h := checkTree_spec h1 b.val (Nat.zero_le _) (by simp [b.isLt])
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h.resolve_left hb

/-- ±Inf in binary32 saturates to ±448.0 (`0x7E` / `0xFE`) in FP8 E4M3FN for any rounding mode. -/
theorem fp8E4M3_inf_saturates (sign : Bool) (rm : Nat) :
    f32ToFp8E4M3 (if sign then 0xFF800000 else 0x7F800000) rm 1 =
      UInt8.ofNat ((if sign then 0x80 else 0) ||| 0x7E) := by
  cases sign <;> rfl

/-- ±Inf in binary32 saturates to max finite ±57344.0 (`0x7B` / `0xFB`) in saturating FP8 E5M2
(`sm = 1`) and maps to ±Inf (`0x7C` / `0xFC`) in non-saturating FP8 E5M2 (`sm = 0`). -/
theorem fp8E5M2_inf_saturates (sign : Bool) (rm : Nat) (sat : Bool) :
    f32ToFp8E5M2 (if sign then 0xFF800000 else 0x7F800000) rm (if sat then 1 else 0) =
      UInt8.ofNat ((if sign then 0x80 else 0) ||| (if sat then 0x7B else 0x7C)) := by
  cases sign <;> cases sat <;> rfl

/-- ±Inf in binary32 saturates to ±6.0 (`0x7` / `0xF`) in FP4 E2M1 for any rounding mode. -/
theorem fp4E2M1_inf_saturates (sign : Bool) (rm : Nat) :
    f32ToFp4E2M1 (if sign then 0xFF800000 else 0x7F800000) rm 1 =
      UInt8.ofNat ((if sign then 0x8 else 0) ||| 0x7) := by
  cases sign <;> rfl

/-- Every valid OCP UE8M0 MX-plane scale byte (`b < 255`) decodes to a strictly positive, finite,
non-NaN binary32 value (`neg = false`, `isNaN = false`, `isInf = false`, `isZero = false`),
while `0xFF` decodes to canonical quiet NaN (`qnan32`). -/
theorem fp8UE8M0_mx_scale_positive_finite :
    (∀ b : Fin 255,
      let x := fp8UE8M0ToF32 (UInt8.ofNat b.val)
      Float.neg .float x = false ∧ Float.isNaN .float x = false ∧
      Float.isInf .float x = false ∧ Float.isZero .float x = false) ∧
    fp8UE8M0ToF32 0xFF = qnan32 := by
  have hall : checkTree 8 0 (fun k =>
      decide (k ≥ 255) ||
        (let x := fp8UE8M0ToF32 (UInt8.ofNat k)
         !Float.neg .float x && !Float.isNaN .float x &&
         !Float.isInf .float x && !Float.isZero .float x)) = true := by
    decide
  refine ⟨fun b => ?_, rfl⟩
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by have := b.isLt; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h.resolve_left (by have := b.isLt; omega) with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, h3, h4⟩

/-- Packing any two 4-bit FP4 E2M1 nibbles into an MX-plane byte (`lo | (hi << 4)`) and extracting
the low and high nibbles (`b &&& 0xF`, `b >>> 4`) recovers both decoded binary32 values exactly. -/
theorem fp4E2M1_mx_plane_nibble_roundtrip :
    ∀ lo hi : Fin 16,
      let byte := UInt8.ofNat (lo.val ||| (hi.val <<< 4))
      fp4E2M1ToF32 (byte &&& 0xF) = fp4E2M1ToF32 (UInt8.ofNat lo.val) ∧
      fp4E2M1ToF32 (byte >>> 4) = fp4E2M1ToF32 (UInt8.ofNat hi.val) := by
  decide

end AIRLean.Sem.PackedFloat
