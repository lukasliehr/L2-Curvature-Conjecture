import Curvature.Optical.MassiveShear.Differentiation.ChartRegular
import Curvature.Optical.MassiveShear.Localized

/-!
# Regularity of every split

For `st:a19-massive-shear:differentiation`. The fields of a split are determined on the slab, so the
regularity of the constructed fields holds for all of them: in every chart of the sphere all spatial
and angular derivatives are jointly continuous up to both time caps, and at a fixed time the fields
are smooth screen tensors.
-/

open Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prepared

open Angular (Sphere Space)
open Differentiation (Reg sliced_prod)
open Heat.Parameter (Time)
open Parabolic (SpatialRegular)
open Sharp (X)

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ} {D : Prepared K T prof S h η}
    {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The fields of a split have all spatial and angular derivatives over the patches. -/
theorem Split.patchReg (H : D.Split U Z) : PatchReg S U ∧ PatchReg S Z :=
  ⟨fun P n => (D.split_reg P n).1.congr (sliced_prod (isOpen_univ.prod isOpen_interior))
      fun z hz => (H.unique D.split hz.1 (P.ang z.2.2)).1,
    fun P n => (D.split_reg P n).2.congr (sliced_prod (isOpen_univ.prod isOpen_interior))
      fun z hz => (H.unique D.split hz.1 (P.ang z.2.2)).2⟩

/-- In every chart of the sphere all spatial and angular derivatives of the fields of a split are
jointly continuous, the time caps included. -/
theorem Split.spatialRegular (H : D.Split U Z) {ψ : OpenPartialHomeomorph Sphere X}
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere) :
    SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        (fun z => U (z.1,z.2.1) (ψ.symm z.2.2)) ∧
      SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        (fun z => Z (z.1,z.2.1) (ψ.symm z.2.2)) :=
  ⟨Reg.spatialRegular fun n => H.patchReg.1.chart D.pos hψ n,
    Reg.spatialRegular fun n => H.patchReg.2.chart D.pos hψ n⟩

/-- At a fixed time the fields of a split are smooth screen tensors in all product charts. -/
theorem Split.sliceField (H : D.Split U Z) {t : ℝ} (ht : t ∈ Icc 0 S) :
    D.phase.SliceField t (fun x θ => U (t,x) θ) ∧ D.phase.SliceField t (fun x θ => Z (t,x) θ) :=
  ⟨H.patchReg.1.slice (G := D.toGeometry) ht fun x θ => H.screen₂ (t,x) ht θ,
    H.patchReg.2.slice (G := D.toGeometry) ht fun x θ => H.screen₁ (t,x) ht θ⟩

end Curvature.Optical.MassiveShear.Prepared
