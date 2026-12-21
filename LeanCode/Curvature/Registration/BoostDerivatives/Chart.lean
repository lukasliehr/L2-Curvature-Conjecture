import Curvature.Registration.SegmentJet.Charts
import Curvature.Geometry.Clock

/-!
# Differentiating a metric pairing along an isometry

For `st:fd034-2:boost-derivatives`, the target normal need not be the
image of the source normal. The Christoffel transformation law on a
set of unique differentiation suffices, even at a face.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Boost

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def chartValue (φ : E → F) (H : F → Form F) (X : E → E) (Y : F → F) (x : E) :=
  -H (φ x) (fderiv ℝ φ x (X x)) (Y (φ x))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {φ : E → F} {G : E → Form E} {H : F → Form F} {X : E → E} {Y : F → F}
    {s D : Set E} {U : Set F} {x : E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chart_smooth (P : MetricPullbackOn φ G H s D U) (hx : x ∈ s)
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y (φ x)) :
    ContDiffAt ℝ ∞ (chartValue φ H X Y) x := by
  have hh := P.target.smooth.contDiffAt (P.target.isOpen.mem_nhds (P.mapsTo hx))
  have hf := P.contDiffAt hx
  exact (((hh.comp x hf).clm_apply ((P.contDiffAt_fderiv hx).clm_apply hX)).clm_apply
    (hY.comp x hf)).neg

theorem chart_derivative (P : MetricPullbackOn φ G H s D U) (hx : x ∈ s)
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y (φ x)) (v : E) :
    fderiv ℝ (chartValue φ H X Y) x v =
      -(H (φ x) (fderiv ℝ φ x (fderiv ℝ X x v + christoffel G x v (X x))) (Y (φ x)) +
        H (φ x) (fderiv ℝ φ x (X x)) (fderiv ℝ Y (φ x) (fderiv ℝ φ x v) +
          christoffel H (φ x) (fderiv ℝ φ x v) (Y (φ x)))) := by
  have hh := ((P.target.smooth.contDiffAt (P.target.isOpen.mem_nhds (P.mapsTo hx))).differentiableAt
    (by simp)).hasFDerivAt
  have hf := ((P.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hdf := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have h := (((hh.comp x hf).clm_apply (hdf.clm_apply
    (hX.differentiableAt (by simp)).hasFDerivAt)).clm_apply
      ((hY.differentiableAt (by simp)).hasFDerivAt.comp x hf)).neg
  change fderiv ℝ (-(fun y => (H ∘ φ) y (fderiv ℝ φ y (X y)) ((Y ∘ φ) y))) x v = _
  rw [h.fderiv]
  simp only [Function.comp_apply,neg_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,map_add,P.target.compatible (P.mapsTo hx),
    P.christoffel_map hx]
  abel

end Curvature.Registration.Boost
