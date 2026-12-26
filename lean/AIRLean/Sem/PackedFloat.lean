import AIRLean.Sem.Float
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Shadow

/-!
# Metal 4.1 / macOS 27 packed numeric formats (FP8 E4M3, FP8 E5M2, FP4 E2M1, UE8M0)

Bit-exact decode and encode of Apple Metal 4.1 OCP microscaling packed numeric formats:
`metal_fp8_e4m3_format`, `metal_fp8_e5m2_format`, `metal_fp4_e2m1_format`, `metal_fp8_ue8m0_format`.
-/

namespace AIRLean.Sem.PackedFloat

open AIRLean.IR
open AIRLean.Sem.Shadow (Sh)

def qnan32 : UInt64 := 0x7fc00000

@[inline] def clz3 (m : Nat) : Nat := if m ≥ 4 then 0 else if m ≥ 2 then 1 else 2

/-- Decode one OCP FP8 E4M3FN byte to binary32 bits. -/
def fp8E4M3ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat
  let sign : UInt64 := UInt64.ofNat ((v >>> 7) <<< 31)
  let exp := (v >>> 3) &&& 0xF
  let mant := v &&& 0x7
  if exp == 0xF && mant == 0x7 then
    qnan32
  else if exp == 0 then
    if mant == 0 then sign
    else
      let shift := clz3 mant + 1
      sign ||| (UInt64.ofNat (121 - shift) <<< 23) ||| (UInt64.ofNat ((mant <<< shift) &&& 0x7) <<< 20)
  else
    sign ||| (UInt64.ofNat (exp + 120) <<< 23) ||| (UInt64.ofNat mant <<< 20)

/-- Decode one OCP FP8 E5M2 byte to binary32 bits. -/
def fp8E5M2ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat
  let sign : UInt64 := UInt64.ofNat ((v >>> 7) <<< 31)
  let exp := (v >>> 2) &&& 0x1F
  let mant := v &&& 0x3
  if exp == 0x1F then
    if mant == 0 then sign ||| 0x7f800000 else qnan32
  else if exp == 0 then
    if mant == 0 then sign
    else
      let shift := if mant ≥ 2 then 1 else 2
      sign ||| (UInt64.ofNat (113 - shift) <<< 23) ||| (UInt64.ofNat ((mant <<< shift) &&& 0x3) <<< 21)
  else
    sign ||| (UInt64.ofNat (exp + 112) <<< 23) ||| (UInt64.ofNat mant <<< 21)

/-- Decode one 4-bit OCP FP4 E2M1 nibble (`0..15`) to binary32 bits. -/
def fp4E2M1ToF32 (nib : UInt8) : UInt64 :=
  let v := nib.toNat &&& 0xF
  let mag : UInt64 := match v &&& 0x7 with
    | 0 => 0x00000000 | 1 => 0x3f000000 | 2 => 0x3f800000 | 3 => 0x3fc00000
    | 4 => 0x40000000 | 5 => 0x40400000 | 6 => 0x40800000 | _ => 0x40c00000
  UInt64.ofNat ((v >>> 3) <<< 31) ||| mag

/-- Decode one OCP FP8 UE8M0 scale byte to binary32 bits. -/
def fp8UE8M0ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat
  if v == 0xFF then qnan32 else if v == 0 then 0x00400000 else UInt64.ofNat v <<< 23

@[inline] def roundInc (rm : Nat) (q rem half : Nat) : Nat :=
  if rm == 0 && (rem > half || (rem == half && (q &&& 1) == 1)) then 1 else 0

@[inline] private def f32ToFp8 (mbits : Nat) (bias eMax : Int) (nanByte clampLim : Nat)
    (minNorm minSub subOff : Int) (ovf : Nat) (bits : UInt64) (rm : Nat) : UInt8 :=
  let u := bits.toNat &&& 0xFFFFFFFF
  let sign := (u >>> 31) <<< 7
  let exp := (u >>> 23) &&& 0xFF
  let mant := u &&& 0x7FFFFF
  if exp == 0xFF && mant != 0 then UInt8.ofNat nanByte
  else if exp == 0xFF then UInt8.ofNat (sign ||| ovf)
  else if exp == 0 && mant == 0 then UInt8.ofNat sign
  else
    let sig := if exp == 0 then mant else (1 <<< 23) ||| mant
    let effExp : Int := if exp == 0 then -126 else (exp : Int) - 127
    if effExp > eMax then UInt8.ofNat (sign ||| ovf)
    else if effExp ≥ minNorm then
      let rsh := 23 - mbits
      let q := (sig >>> rsh) &&& ((1 <<< mbits) - 1)
      let rem := sig &&& ((1 <<< rsh) - 1)
      let raw := ((effExp + bias).toNat <<< mbits) + q + roundInc rm q rem (1 <<< (rsh - 1))
      UInt8.ofNat (sign ||| (if raw ≥ clampLim then ovf else raw))
    else if effExp ≥ minSub then
      let sh := (subOff - effExp).toNat
      let q := sig >>> sh
      let rem := sig &&& ((1 <<< sh) - 1)
      UInt8.ofNat (sign ||| (q + roundInc rm q rem (1 <<< (sh - 1))))
    else UInt8.ofNat sign

def f32ToFp8E4M3 (bits : UInt64) (rm : Nat := 0) (_sm : Nat := 1) : UInt8 :=
  f32ToFp8 3 7 8 0x7F 0x7F (-6) (-10) 14 0x7E bits rm

def f32ToFp8E5M2 (bits : UInt64) (rm : Nat := 0) (sm : Nat := 0) : UInt8 :=
  f32ToFp8 2 15 15 0x7E 0x7C (-14) (-17) 7 (if sm != 0 then 0x7B else 0x7C) bits rm

def f32ToFp4E2M1 (bits : UInt64) (rm : Nat := 0) (_sm : Nat := 1) : UInt8 :=
  let u := bits.toNat &&& 0xFFFFFFFF
  let sign := (u >>> 31) <<< 3
  let exp := (u >>> 23) &&& 0xFF
  let mant := u &&& 0x7FFFFF
  if exp == 0xFF && mant != 0 then 0
  else if exp == 0xFF then UInt8.ofNat (sign ||| 0x7)
  else if exp == 0 && mant == 0 then UInt8.ofNat sign
  else
    let a := u &&& 0x7FFFFFFF
    let mag : Nat :=
      if rm == 0 then
        if a ≤ 0x3e800000 then 0 else if a < 0x3f400000 then 1 else if a ≤ 0x3fa00000 then 2
        else if a < 0x3fe00000 then 3 else if a ≤ 0x40200000 then 4 else if a < 0x40600000 then 5
        else if a ≤ 0x40a00000 then 6 else 7
      else
        if a < 0x3f000000 then 0 else if a < 0x3f800000 then 1 else if a < 0x3fc00000 then 2
        else if a < 0x40000000 then 3 else if a < 0x40400000 then 4 else if a < 0x40800000 then 5
        else if a < 0x40c00000 then 6 else 7
    UInt8.ofNat (sign ||| mag)

/-! ## AIR intrinsic evaluation (`air.unpack.f.pn*`, `air.pack.f.pn*`) -/

def isPackedNumeric (name : String) : Bool :=
  name.startsWith "air.pack.f.pn" || name.startsWith "air.unpack.f.pn"

inductive PackedFmt where | e4m3 | e5m2 | ue8m0 | e2m1 deriving BEq, Repr

def parsePackedToken (tok : String) : Option (Nat × PackedFmt) := do
  if !tok.startsWith "pn" then none
  let rest := (tok.drop 2).toString
  if rest.endsWith "e4m3" then return (← (rest.dropEnd 4).toString.toNat?, .e4m3)
  else if rest.endsWith "e5m2" then return (← (rest.dropEnd 4).toString.toNat?, .e5m2)
  else if rest.endsWith "ue8m0" then return (← (rest.dropEnd 5).toString.toNat?, .ue8m0)
  else if rest.endsWith "e2m1" then return (← (rest.dropEnd 4).toString.toNat?, .e2m1)
  else none

def packedOpInfo? (name : String) : Option (Bool × Nat × PackedFmt) :=
  match name.splitOn "." with
  | ["air", op, "f", ptok, "f", _] =>
    if op == "pack" || op == "unpack" then (parsePackedToken ptok).map fun (n, fmt) => (op == "pack", n, fmt)
    else none
  | _ => none

def bytesOfVal? : Val → Option (Array UInt8)
  | .vec xs => xs.foldlM (fun acc v => match v with
      | .int 8 b => some (acc.push (UInt8.ofNat (b.toNat &&& 0xFF))) | _ => none) #[]
  | _ => none

private def decodePackedBytes (fmt : PackedFmt) (conv : UInt64 → Val) (bs : Array UInt8) : Array Val :=
  match fmt with
  | .e4m3 => bs.map fun b => conv (fp8E4M3ToF32 b)
  | .e5m2 => bs.map fun b => conv (fp8E5M2ToF32 b)
  | .ue8m0 => bs.map fun b => conv (fp8UE8M0ToF32 b)
  | .e2m1 => bs.foldl (fun acc b =>
      acc.push (conv (fp4E2M1ToF32 (b &&& 0xF))) |>.push (conv (fp4E2M1ToF32 (b >>> 4)))) #[]

def decodePackedVal? (fmt : PackedFmt) (v : Val) : Option (Array Val) := do
  let bs ← match v with | .int 8 b => some #[UInt8.ofNat (b.toNat &&& 0xFF)] | _ => bytesOfVal? v
  some (decodePackedBytes fmt (.flt .float) bs)

def parseFKindSuffix (tok : String) : Option FKind :=
  if tok.endsWith "bf16" then some .bfloat else if tok.endsWith "f16" then some .half
  else if tok.endsWith "f32" then some .float else none

@[inline] def fromF32 (fk : FKind) (x : UInt64) : Val :=
  match fk with | .float => .flt .float x | k => .flt k (Float.cvtR .float k (Float.roundE k) x)

@[inline] def toF32? : Val → Option UInt64
  | .flt .float b => some b
  | .flt .bfloat b => some (b <<< 16)
  | .flt k b => some (Float.cvtR k .float (Float.roundE .float) b)
  | _ => none

def evalPackUnpack (name : String) (args : Array Val) (shs : Array Sh) : Option (Val × Sh) := do
  match name.splitOn "." with
  | ["air", "unpack", "f", ptok, "f", ftok] =>
    if args.size != 1 then none
    let (n, fmt) ← parsePackedToken ptok
    let fk ← parseFKindSuffix ftok
    let bs ← bytesOfVal? args[0]!
    if bs.size * (if fmt == .e2m1 then 2 else 1) != n then none
    some (.vec (decodePackedBytes fmt (fromF32 fk) bs), shs.getD 0 {})
  | ["air", "pack", "f", ptok, "f", _ftok] =>
    if args.size != 3 then none
    let (n, fmt) ← parsePackedToken ptok
    let .vec xs := args[0]! | none
    if xs.size != n then none
    let .int _ rm64 := args[1]! | none
    let .int _ sm64 := args[2]! | none
    let rm := rm64.toNat &&& 0xFF
    let sm := sm64.toNat &&& 0xFF
    if rm > 1 || sm > 1 || ((fmt == .e4m3 || fmt == .e2m1) && sm != 1) then none
    let f32s ← xs.mapM toF32?
    let sh := (shs.getD 0 {}).join ((shs.getD 1 {}).join (shs.getD 2 {}))
    let bs ← match fmt with
      | .e4m3 => some (f32s.map fun u => .int 8 (UInt64.ofNat (f32ToFp8E4M3 u rm sm).toNat))
      | .e5m2 => some (f32s.map fun u => .int 8 (UInt64.ofNat (f32ToFp8E5M2 u rm sm).toNat))
      | .ue8m0 => none
      | .e2m1 =>
        if n % 2 != 0 then none
        else some <| Array.ofFn fun (i : Fin (n / 2)) =>
          let lo := (f32ToFp4E2M1 f32s[2 * i.val]! rm sm).toNat &&& 0xF
          let hi := (f32ToFp4E2M1 f32s[2 * i.val + 1]! rm sm).toNat &&& 0xF
          .int 8 (UInt64.ofNat (lo ||| (hi <<< 4)))
    some (.vec bs, sh)
  | _ => none

/-! ## Soundness & round-trip theorems -/

private def checkTree : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | d + 1, base, p => checkTree d base p && checkTree d (base + 2 ^ d) p

private theorem checkTree_spec : ∀ {d base : Nat} {p : Nat → Bool},
    checkTree d base p = true → ∀ k, base ≤ k → k < base + 2 ^ d → p k = true
  | 0, base, _, h, k, hlo, hhi => by simp only [show k = base by omega]; exact h
  | d + 1, base, p, h, k, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : k < base + 2 ^ d
    · exact checkTree_spec h.1 k hlo hlt
    · exact checkTree_spec h.2 k (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem checkTree_fin_imp {n : Nat} (cond q : Nat → Bool) (b : Fin n)
    (hc : cond b.val = true) (hn : n ≤ 256)
    (h : checkTree 8 0 (fun k => !cond k || q k) = true) : q b.val = true := by
  have hb := checkTree_spec h b.val (Nat.zero_le _) (by have := b.isLt; omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hb; exact hb.resolve_left (by simp [hc])

theorem fp4E2M1_roundtrip :
    ∀ n : Fin 16, f32ToFp4E2M1 (fp4E2M1ToF32 (UInt8.ofNat n.val)) 0 1 = UInt8.ofNat n.val := by decide

theorem fp8E4M3_finite_roundtrip :
    ∀ b : Fin 256, (b.val &&& 0x7F) ≠ 0x7F →
      f32ToFp8E4M3 (fp8E4M3ToF32 (UInt8.ofNat b.val)) 0 1 = UInt8.ofNat b.val :=
  fun b hb => beq_iff_eq.1 (checkTree_fin_imp (fun k => decide ((k &&& 0x7F) ≠ 0x7F))
    (fun k => f32ToFp8E4M3 (fp8E4M3ToF32 (UInt8.ofNat k)) 0 1 == UInt8.ofNat k) b (decide_eq_true hb) (by omega) (by decide))

theorem fp8E5M2_nonnan_roundtrip :
    ∀ b : Fin 256, ((b.val &&& 0x7C) ≠ 0x7C ∨ (b.val &&& 0x03) = 0) →
      f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat b.val)) 0 0 = UInt8.ofNat b.val :=
  fun b hb => beq_iff_eq.1 (checkTree_fin_imp (fun k => decide ((k &&& 0x7C) ≠ 0x7C ∨ (k &&& 0x03) = 0))
    (fun k => f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat k)) 0 0 == UInt8.ofNat k) b (decide_eq_true hb) (by omega) (by decide))

theorem fp8UE8M0_nonnan :
    ∀ b : Fin 255, Float.isNaN .float (fp8UE8M0ToF32 (UInt8.ofNat b.val)) = false :=
  fun b => (Bool.not_eq_true' _).mp (checkTree_fin_imp (fun k => decide (k < 255))
    (fun k => !Float.isNaN .float (fp8UE8M0ToF32 (UInt8.ofNat k))) b (decide_eq_true b.isLt) (by omega) (by decide))

theorem fp4E2M1_rtz_roundtrip :
    ∀ n : Fin 16, f32ToFp4E2M1 (fp4E2M1ToF32 (UInt8.ofNat n.val)) 1 1 = UInt8.ofNat n.val := by decide

theorem fp8E4M3_finite_rtz_roundtrip :
    ∀ b : Fin 256, (b.val &&& 0x7F) ≠ 0x7F →
      f32ToFp8E4M3 (fp8E4M3ToF32 (UInt8.ofNat b.val)) 1 1 = UInt8.ofNat b.val :=
  fun b hb => beq_iff_eq.1 (checkTree_fin_imp (fun k => decide ((k &&& 0x7F) ≠ 0x7F))
    (fun k => f32ToFp8E4M3 (fp8E4M3ToF32 (UInt8.ofNat k)) 1 1 == UInt8.ofNat k) b (decide_eq_true hb) (by omega) (by decide))

theorem fp8E5M2_nonnan_rtz_roundtrip :
    ∀ b : Fin 256, ((b.val &&& 0x7C) ≠ 0x7C ∨ (b.val &&& 0x03) = 0) →
      f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat b.val)) 1 0 = UInt8.ofNat b.val :=
  fun b hb => beq_iff_eq.1 (checkTree_fin_imp (fun k => decide ((k &&& 0x7C) ≠ 0x7C ∨ (k &&& 0x03) = 0))
    (fun k => f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat k)) 1 0 == UInt8.ofNat k) b (decide_eq_true hb) (by omega) (by decide))

theorem fp8E5M2_finite_sat_roundtrip :
    ∀ (rm : Fin 2) (b : Fin 256), (b.val &&& 0x7C) ≠ 0x7C →
      f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat b.val)) rm.val 1 = UInt8.ofNat b.val := by
  intro ⟨v, hv⟩ b hb
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
  · exact beq_iff_eq.1 (checkTree_fin_imp (fun k => decide ((k &&& 0x7C) ≠ 0x7C))
      (fun k => f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat k)) 0 1 == UInt8.ofNat k) b (decide_eq_true hb) (by omega) (by decide))
  · exact beq_iff_eq.1 (checkTree_fin_imp (fun k => decide ((k &&& 0x7C) ≠ 0x7C))
      (fun k => f32ToFp8E5M2 (fp8E5M2ToF32 (UInt8.ofNat k)) 1 1 == UInt8.ofNat k) b (decide_eq_true hb) (by omega) (by decide))

theorem fp8E4M3_inf_saturates (sign : Bool) (rm : Nat) :
    f32ToFp8E4M3 (if sign then 0xFF800000 else 0x7F800000) rm 1 =
      UInt8.ofNat ((if sign then 0x80 else 0) ||| 0x7E) := by cases sign <;> rfl

theorem fp8E5M2_inf_saturates (sign : Bool) (rm : Nat) (sat : Bool) :
    f32ToFp8E5M2 (if sign then 0xFF800000 else 0x7F800000) rm (if sat then 1 else 0) =
      UInt8.ofNat ((if sign then 0x80 else 0) ||| (if sat then 0x7B else 0x7C)) := by
  cases sign <;> cases sat <;> rfl

theorem fp4E2M1_inf_saturates (sign : Bool) (rm : Nat) :
    f32ToFp4E2M1 (if sign then 0xFF800000 else 0x7F800000) rm 1 =
      UInt8.ofNat ((if sign then 0x8 else 0) ||| 0x7) := by cases sign <;> rfl

theorem fp8UE8M0_mx_scale_positive_finite :
    (∀ b : Fin 255,
      let x := fp8UE8M0ToF32 (UInt8.ofNat b.val)
      Float.neg .float x = false ∧ Float.isNaN .float x = false ∧
      Float.isInf .float x = false ∧ Float.isZero .float x = false) ∧
    fp8UE8M0ToF32 0xFF = qnan32 := by
  refine ⟨fun b => ?_, rfl⟩
  have h := checkTree_fin_imp (fun k => decide (k < 255))
    (fun k => let x := fp8UE8M0ToF32 (UInt8.ofNat k)
      !Float.neg .float x && !Float.isNaN .float x && !Float.isInf .float x && !Float.isZero .float x)
    b (decide_eq_true b.isLt) (by omega) (by decide)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem fp4E2M1_mx_plane_nibble_roundtrip :
    ∀ lo hi : Fin 16,
      let byte := UInt8.ofNat (lo.val ||| (hi.val <<< 4))
      fp4E2M1ToF32 (byte &&& 0xF) = fp4E2M1ToF32 (UInt8.ofNat lo.val) ∧
      fp4E2M1ToF32 (byte >>> 4) = fp4E2M1ToF32 (UInt8.ofNat hi.val) := by decide

end AIRLean.Sem.PackedFloat
