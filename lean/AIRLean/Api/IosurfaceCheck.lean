/-!
# IOSurface & Multi-Planar YCbCr (`NV12`/`P010`) Geometry & Stride Verifier (`AIRLean.Api.IosurfaceCheck`)
-/

namespace AIRLean.Api.IosurfaceCheck

inductive PixelFormat where
  | nv12 | p010 | i420 | bgra8
  deriving Repr, DecidableEq, BEq

def chromaDim (d : Nat) : Nat := (d + 1) / 2
def buggyChromaDim (d : Nat) : Nat := d / 2

def PixelFormat.planeCount : PixelFormat → Nat
  | .nv12 | .p010 => 2 | .i420 => 3 | .bgra8 => 1

def expectedPlaneGeom (fmt : PixelFormat) (lumaW lumaH planeIdx : Nat) : Option (Nat × Nat × Nat) :=
  match fmt, planeIdx with
  | .nv12, 0 | .i420, 0 => some (lumaW, lumaH, 1)
  | .nv12, 1 => some (chromaDim lumaW, chromaDim lumaH, 2)
  | .p010, 0 => some (lumaW, lumaH, 2)
  | .p010, 1 => some (chromaDim lumaW, chromaDim lumaH, 4)
  | .i420, 1 | .i420, 2 => some (chromaDim lumaW, chromaDim lumaH, 1)
  | .bgra8, 0 => some (lumaW, lumaH, 4)
  | _, _ => none

structure PlaneSpec where
  planeIdx : Nat
  width : Nat
  height : Nat
  bytesPerRow : Nat
  bytesPerElement : Nat
  offset : Nat
  allocBytes : Nat
  minRowAlign : Nat := 16
  deriving Repr, DecidableEq, BEq

structure IosurfaceDesc where
  format : PixelFormat
  lumaWidth : Nat
  lumaHeight : Nat
  planes : List PlaneSpec
  deriving Repr, DecidableEq

inductive IosurfaceFinding where
  | missingPlane (expectedCount actualCount : Nat)
  | chromaUnderalloc (planeIdx actualDim requiredDim : Nat) (axis : String)
  | elemSizeMismatch (planeIdx actualBpe requiredBpe : Nat)
  | invalidAlign (planeIdx minRowAlign : Nat)
  | strideUnaligned (planeIdx bytesPerRow minRowAlign : Nat)
  | strideTooSmall (planeIdx bytesPerRow minRequired : Nat)
  | planeOutOfBounds (planeIdx requiredBytes allocBytes : Nat)
  deriving Repr, DecidableEq, BEq

def checkPlaneStride (p : PlaneSpec) : List IosurfaceFinding :=
  (if p.minRowAlign == 0 then [.invalidAlign p.planeIdx 0]
   else if p.bytesPerRow % p.minRowAlign != 0 then [.strideUnaligned p.planeIdx p.bytesPerRow p.minRowAlign]
   else []) ++
  (if p.bytesPerRow < p.width * p.bytesPerElement then
     [.strideTooSmall p.planeIdx p.bytesPerRow (p.width * p.bytesPerElement)] else []) ++
  (if p.allocBytes < p.offset + p.height * p.bytesPerRow then
     [.planeOutOfBounds p.planeIdx (p.offset + p.height * p.bytesPerRow) p.allocBytes] else [])

def checkPlane (fmt : PixelFormat) (lumaW lumaH : Nat) (p : PlaneSpec) : List IosurfaceFinding :=
  let geomErrs := match expectedPlaneGeom fmt lumaW lumaH p.planeIdx with
    | none => []
    | some (reqW, reqH, reqBpe) =>
      (if p.width < reqW then [.chromaUnderalloc p.planeIdx p.width reqW "width"] else []) ++
      (if p.height < reqH then [.chromaUnderalloc p.planeIdx p.height reqH "height"] else []) ++
      (if p.bytesPerElement < reqBpe then [.elemSizeMismatch p.planeIdx p.bytesPerElement reqBpe] else [])
  geomErrs ++ checkPlaneStride p

def checkIosurface (desc : IosurfaceDesc) : List IosurfaceFinding :=
  (if desc.planes.length < desc.format.planeCount then [.missingPlane desc.format.planeCount desc.planes.length] else []) ++
  desc.planes.flatMap (checkPlane desc.format desc.lumaWidth desc.lumaHeight)

/-! ## Soundness Theorems -/

theorem oddWidth_half_underalloc (w : Nat) (hodd : w % 2 = 1) :
    buggyChromaDim w < chromaDim w ∧
    ∀ (h : Nat) (p : PlaneSpec), p.planeIdx = 1 → p.width = buggyChromaDim w →
      IosurfaceFinding.chromaUnderalloc 1 (buggyChromaDim w) (chromaDim w) "width" ∈
        checkPlane .nv12 w h p := by
  have hlt : buggyChromaDim w < chromaDim w := by unfold buggyChromaDim chromaDim; omega
  exact ⟨hlt, fun h p hidx hw => by simp [checkPlane, expectedPlaneGeom, hidx, hw, hlt]⟩

theorem iosurface_stride_sound (p : PlaneSpec) (hok : checkPlaneStride p = []) :
    p.minRowAlign > 0 ∧ p.minRowAlign ∣ p.bytesPerRow ∧
    p.width * p.bytesPerElement ≤ p.bytesPerRow ∧
    p.offset + p.height * p.bytesPerRow ≤ p.allocBytes ∧
    ∀ x y, x < p.width → y < p.height →
      p.offset + y * p.bytesPerRow + (x + 1) * p.bytesPerElement ≤ p.allocBytes := by
  unfold checkPlaneStride at hok
  simp only [List.append_eq_nil_iff] at hok
  obtain ⟨⟨halign, hrow⟩, hext⟩ := hok
  have ⟨halignPos, hdvd⟩ : p.minRowAlign > 0 ∧ p.minRowAlign ∣ p.bytesPerRow := by
    split at halign
    · cases halign
    · split at halign
      · cases halign
      · rename_i hne hmod; simp_all; exact ⟨by omega, Nat.dvd_of_mod_eq_zero hmod⟩
  have hstride : p.width * p.bytesPerElement ≤ p.bytesPerRow := by split at hrow; cases hrow; omega
  have hextLe : p.offset + p.height * p.bytesPerRow ≤ p.allocBytes := by split at hext; cases hext; omega
  refine ⟨halignPos, hdvd, hstride, hextLe, fun x y hx hy => ?_⟩
  have hxm := Nat.mul_le_mul_right p.bytesPerElement (show x + 1 ≤ p.width from hx)
  have hym := Nat.mul_le_mul_right p.bytesPerRow (show y + 1 ≤ p.height from hy)
  have hstep : y * p.bytesPerRow + p.bytesPerRow = (y + 1) * p.bytesPerRow := by rw [Nat.succ_mul]
  omega

end AIRLean.Api.IosurfaceCheck
