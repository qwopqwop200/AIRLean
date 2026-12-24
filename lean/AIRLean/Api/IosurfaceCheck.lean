/-!
# IOSurface & Multi-Planar YCbCr (`NV12`/`P010`) Geometry & Stride Verifier
(`AIRLean.Api.IosurfaceCheck`)

Verifies multi-planar video/IOSurface Metal texture descriptors in unbounded `Nat` arithmetic
(no 32-bit overflow masking):

* Exact 4:2:0 chroma plane dimension formula `chromaDim d = (d + 1) / 2` versus the classic
  buggy floor-division formula `buggyChromaDim d = d / 2` that under-allocates odd-width or
  odd-height `NV12`/`P010`/`I420` chroma planes by 1 texel row/column.
* `bytesPerRow` alignment (`minRowAlign ∣ bytesPerRow`) and minimum row width
  (`width * bytesPerElement ≤ bytesPerRow`).
* Backing allocation extent (`offset + height * bytesPerRow ≤ allocBytes`), proving every
  in-bounds texel `(x, y)` lies strictly within `[0, allocBytes)`.
-/

namespace AIRLean.Api.IosurfaceCheck

/-- Multi-planar and single-planar IOSurface pixel formats. -/
inductive PixelFormat where
  | nv12   -- 2 planes: Y (1 B/px), interleaved CbCr (2 B/chroma-px, 4:2:0)
  | p010   -- 2 planes: Y (2 B/px), interleaved CbCr (4 B/chroma-px, 4:2:0)
  | i420   -- 3 planes: Y (1 B/px), U (1 B/chroma-px), V (1 B/chroma-px, 4:2:0)
  | bgra8  -- 1 plane: BGRA8 (4 B/px)
  deriving Repr, DecidableEq, BEq

/-- Exact 4:2:0 chroma plane dimension for a luma dimension `d` (`⌈d / 2⌉ = (d + 1) / 2`). -/
def chromaDim (d : Nat) : Nat := (d + 1) / 2

/-- Buggy floor-division chroma dimension (`⌊d / 2⌋ = d / 2`), which under-allocates whenever
`d` is odd. -/
def buggyChromaDim (d : Nat) : Nat := d / 2

/-- Expected plane count for a `PixelFormat`. -/
def PixelFormat.planeCount : PixelFormat → Nat
  | .nv12 => 2
  | .p010 => 2
  | .i420 => 3
  | .bgra8 => 1

/-- Expected `(width, height, bytesPerElement)` for plane `planeIdx` of a surface with
luma dimensions `(lumaW, lumaH)`. -/
def expectedPlaneGeom (fmt : PixelFormat) (lumaW lumaH planeIdx : Nat) :
    Option (Nat × Nat × Nat) :=
  match fmt, planeIdx with
  | .nv12, 0 => some (lumaW, lumaH, 1)
  | .nv12, 1 => some (chromaDim lumaW, chromaDim lumaH, 2)
  | .p010, 0 => some (lumaW, lumaH, 2)
  | .p010, 1 => some (chromaDim lumaW, chromaDim lumaH, 4)
  | .i420, 0 => some (lumaW, lumaH, 1)
  | .i420, 1 => some (chromaDim lumaW, chromaDim lumaH, 1)
  | .i420, 2 => some (chromaDim lumaW, chromaDim lumaH, 1)
  | .bgra8, 0 => some (lumaW, lumaH, 4)
  | _, _ => none

/-- Description of one allocated plane of an IOSurface / Metal texture view. -/
structure PlaneSpec where
  planeIdx : Nat
  width : Nat
  height : Nat
  bytesPerRow : Nat
  bytesPerElement : Nat
  offset : Nat
  allocBytes : Nat
  /-- Hardware minimum `bytesPerRow` alignment in bytes (e.g., 16 or 64 on Apple Silicon). -/
  minRowAlign : Nat := 16
  deriving Repr, DecidableEq, BEq

/-- Full multi-planar IOSurface descriptor. -/
structure IosurfaceDesc where
  format : PixelFormat
  lumaWidth : Nat
  lumaHeight : Nat
  planes : List PlaneSpec
  deriving Repr, DecidableEq

/-- Findings raised by the IOSurface & multi-planar YCbCr verifier. -/
inductive IosurfaceFinding where
  | missingPlane (expectedCount actualCount : Nat)
  | chromaUnderalloc (planeIdx actualDim requiredDim : Nat) (axis : String)
  | elemSizeMismatch (planeIdx actualBpe requiredBpe : Nat)
  | invalidAlign (planeIdx minRowAlign : Nat)
  | strideUnaligned (planeIdx bytesPerRow minRowAlign : Nat)
  | strideTooSmall (planeIdx bytesPerRow minRequired : Nat)
  | planeOutOfBounds (planeIdx requiredBytes allocBytes : Nat)
  deriving Repr, DecidableEq, BEq

/-- Verify `bytesPerRow` alignment, minimum row stride, and total allocation extent of one plane. -/
def checkPlaneStride (p : PlaneSpec) : List IosurfaceFinding :=
  let alignErr :=
    if p.minRowAlign == 0 then
      [.invalidAlign p.planeIdx 0]
    else if p.bytesPerRow % p.minRowAlign != 0 then
      [.strideUnaligned p.planeIdx p.bytesPerRow p.minRowAlign]
    else []
  let rowErr :=
    let minReq := p.width * p.bytesPerElement
    if p.bytesPerRow < minReq then
      [.strideTooSmall p.planeIdx p.bytesPerRow minReq]
    else []
  let extErr :=
    let reqBytes := p.offset + p.height * p.bytesPerRow
    if p.allocBytes < reqBytes then
      [.planeOutOfBounds p.planeIdx reqBytes p.allocBytes]
    else []
  alignErr ++ rowErr ++ extErr

/-- Verify plane geometry against expected luma/chroma dimensions and element byte size,
plus stride and allocation bounds. -/
def checkPlane (fmt : PixelFormat) (lumaW lumaH : Nat) (p : PlaneSpec) :
    List IosurfaceFinding :=
  let geomErrs :=
    match expectedPlaneGeom fmt lumaW lumaH p.planeIdx with
    | none => []
    | some (reqW, reqH, reqBpe) =>
      (if p.width < reqW then [.chromaUnderalloc p.planeIdx p.width reqW "width"] else []) ++
      (if p.height < reqH then [.chromaUnderalloc p.planeIdx p.height reqH "height"] else []) ++
      (if p.bytesPerElement < reqBpe then [.elemSizeMismatch p.planeIdx p.bytesPerElement reqBpe] else [])
  geomErrs ++ checkPlaneStride p

/-- Verify an entire multi-planar IOSurface descriptor. -/
def checkIosurface (desc : IosurfaceDesc) : List IosurfaceFinding :=
  let countErr :=
    if desc.planes.length < desc.format.planeCount then
      [.missingPlane desc.format.planeCount desc.planes.length]
    else []
  countErr ++ desc.planes.flatMap (checkPlane desc.format desc.lumaWidth desc.lumaHeight)

/-! ## Soundness Theorems -/

/-- **Odd-dimension floor-division under-allocation**: for every odd luma dimension `w`
(`w % 2 = 1`), `buggyChromaDim w < chromaDim w`, and an `NV12` (or `P010`) chroma plane
allocated with `width = buggyChromaDim w` is guaranteed to trigger `chromaUnderalloc`. -/
theorem oddWidth_half_underalloc (w : Nat) (hodd : w % 2 = 1) :
    buggyChromaDim w < chromaDim w ∧
    ∀ (h : Nat) (p : PlaneSpec),
      p.planeIdx = 1 →
      p.width = buggyChromaDim w →
      IosurfaceFinding.chromaUnderalloc 1 (buggyChromaDim w) (chromaDim w) "width" ∈
        checkPlane .nv12 w h p := by
  have hlt : buggyChromaDim w < chromaDim w := by
    unfold buggyChromaDim chromaDim
    omega
  refine ⟨hlt, ?_⟩
  intro h p hidx hw
  unfold checkPlane expectedPlaneGeom
  simp [hidx, hw, hlt]

/-- **IOSurface stride & extent soundness**: if `checkPlaneStride p = []`, then:
1. `p.minRowAlign > 0` and `p.minRowAlign ∣ p.bytesPerRow`;
2. `p.width * p.bytesPerElement ≤ p.bytesPerRow`;
3. `p.offset + p.height * p.bytesPerRow ≤ p.allocBytes`;
4. Every texel `(x, y)` with `x < p.width` and `y < p.height` has its full element byte span
   ending at `p.offset + y * p.bytesPerRow + (x + 1) * p.bytesPerElement ≤ p.allocBytes`. -/
theorem iosurface_stride_sound (p : PlaneSpec) (hok : checkPlaneStride p = []) :
    p.minRowAlign > 0 ∧
    p.minRowAlign ∣ p.bytesPerRow ∧
    p.width * p.bytesPerElement ≤ p.bytesPerRow ∧
    p.offset + p.height * p.bytesPerRow ≤ p.allocBytes ∧
    ∀ x y, x < p.width → y < p.height →
      p.offset + y * p.bytesPerRow + (x + 1) * p.bytesPerElement ≤ p.allocBytes := by
  unfold checkPlaneStride at hok
  simp only [List.append_eq_nil_iff] at hok
  obtain ⟨⟨halign, hrow⟩, hext⟩ := hok
  have halignPos : p.minRowAlign > 0 := by
    by_cases h : p.minRowAlign = 0
    · simp [h] at halign
    · omega
  have halignNe : (p.minRowAlign == 0) = false := beq_false_of_ne (by omega)
  have hmod : p.bytesPerRow % p.minRowAlign = 0 := by
    simp only [halignNe, Bool.false_eq_true, ↓reduceIte] at halign
    by_cases hne : p.bytesPerRow % p.minRowAlign = 0
    · exact hne
    · have hbne : (p.bytesPerRow % p.minRowAlign != 0) = true := bne_iff_ne.mpr hne
      simp [hbne] at halign
  have hdvd : p.minRowAlign ∣ p.bytesPerRow := Nat.dvd_of_mod_eq_zero hmod
  have hstride : p.width * p.bytesPerElement ≤ p.bytesPerRow := by
    by_cases hlt : p.bytesPerRow < p.width * p.bytesPerElement
    · simp [hlt] at hrow
    · exact Nat.le_of_not_lt hlt
  have hextLe : p.offset + p.height * p.bytesPerRow ≤ p.allocBytes := by
    by_cases hlt : p.allocBytes < p.offset + p.height * p.bytesPerRow
    · simp [hlt] at hext
    · exact Nat.le_of_not_lt hlt
  refine ⟨halignPos, hdvd, hstride, hextLe, ?_⟩
  intro x y hx hy
  have hx1 : x + 1 ≤ p.width := hx
  have hxm : (x + 1) * p.bytesPerElement ≤ p.width * p.bytesPerElement :=
    Nat.mul_le_mul_right p.bytesPerElement hx1
  have hy1 : y + 1 ≤ p.height := hy
  have hym : (y + 1) * p.bytesPerRow ≤ p.height * p.bytesPerRow :=
    Nat.mul_le_mul_right p.bytesPerRow hy1
  have hstep : y * p.bytesPerRow + p.bytesPerRow = (y + 1) * p.bytesPerRow := by
    rw [Nat.succ_mul]
  omega

end AIRLean.Api.IosurfaceCheck
