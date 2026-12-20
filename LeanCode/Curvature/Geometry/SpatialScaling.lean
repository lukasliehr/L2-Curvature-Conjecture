import Curvature.Geometry.SpatialScaling.Square
import Curvature.Geometry.SpatialScaling.Volume
import Curvature.Geometry.Distance.Paths
import Curvature.Geometry.SpatialNorms

/-!
# Rescaling Riemannian length distance

`st:fd008-1:distance`, with the volume and extended integral identities
in `st:fd008-1:volume` and `st:fd008-1:square-integral` imported above.
The scaled field is fixed by the formula in the type of `hh`. The two
metrics have precisely the same admissible paths. The positive finite
factor commutes even with an empty infimum, so endpoints need not lie
in the same component for the extended identity.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.SpatialScaling
open IsRiemannian (Admissible)

section Length

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {g : BilinearField 𝓘(ℝ, E) M}
    (hg : IsRiemannian 𝓘(ℝ, E) g) {r : ℝ} (hr : 0 < r)
    (hh : IsRiemannian 𝓘(ℝ, E) ((r ^ 2)⁻¹ • g)) {p q : M}

include hr

theorem speed_scale (γ : ℝ → M) (t : ℝ) :
    hh.speed γ t = r⁻¹ * hg.speed γ t := by
  rw [hh.speed_eq, hg.speed_eq]
  change √((r^2)⁻¹ * _) = _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hr.le]
  rfl

theorem cutSpeed_scale (P : Admissible E p q) (t : ℝ) :
    hh.cutSpeed P t = r⁻¹ * hg.cutSpeed P t := by
  unfold IsRiemannian.cutSpeed
  split
  · rw [mul_zero]
  · exact speed_scale hg hr hh _ _

theorem length_scale (P : Admissible E p q) :
    hh.length P = r⁻¹ * hg.length P := by
  unfold IsRiemannian.length
  simp_rw [cutSpeed_scale hg hr hh]
  exact integral_const_mul _ _

theorem edist_scale (p q : M) :
    hh.edist p q = ENNReal.ofReal r⁻¹ * hg.edist p q := by
  rw [hh.edist_eq_iInf_length, hg.edist_eq_iInf_length,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne' ENNReal.ofReal_ne_top]
  exact iInf_congr fun P => by rw [length_scale hg hr hh, ENNReal.ofReal_mul (inv_pos.mpr hr).le]

theorem dist_scale [PreconnectedSpace M] (p q : M) :
    hh.dist p q = r⁻¹ * hg.dist p q := by
  rw [IsRiemannian.dist, IsRiemannian.dist, edist_scale hg hr hh,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hr).le]

end Length

/-- All real radii, with the empty ball at nonpositive radius. -/
theorem spatialBall_scale {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {g : BilinearField 𝓘(ℝ, E) M}
    (hg : IsRiemannian 𝓘(ℝ, E) g) {r : ℝ} (hr : 0 < r)
    (hh : IsRiemannian 𝓘(ℝ, E) ((r ^ 2)⁻¹ • g)) (p : M) (ρ : ℝ) :
    hh.spatialBall p ρ = hg.spatialBall p (r * ρ) := by
  ext q
  change hh.edist p q < ENNReal.ofReal ρ ↔ hg.edist p q < ENNReal.ofReal (r * ρ)
  rw [edist_scale hg hr hh, ENNReal.ofReal_mul hr.le,
    ← ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]

end Curvature.SpatialScaling
