import Curvature.Harmonic.RadiusProperties.Lipschitz
import Curvature.Harmonic.RadiusProperties.Calculus
import Curvature.Geometry.SpatialScaling

/-!
# Rescaling admissible charts and harmonic radii

For `sc:harmonic:radius-properties`, use the intrinsic distance and ball
identities of `SpatialScaling`. The two scale factors in the harmonic
chart bound cancel exactly. Rescaling back gives equality of the
extended suprema, including when a chart family is empty or unbounded.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open LimitNotation

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {χ : OpenPartialHomeomorph M X}
    {p : M} {s r ε : ℝ}

theorem IsHarmonicChart.rescaled (h : IsHarmonicChart hg p r ε χ) (hs : 0 < s) :
    IsHarmonicChart (rescaled_metric hg hs) p (s⁻¹*r) ε (rescaledChart χ hs) := by
  refine ⟨mul_pos (inv_pos.mpr hs) h.positive,h.tolerance,rescaledChart_atlas hs h.atlas,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [rescaledChart_source,h.source,SpatialScaling.spatialBall_scale hg hs,
      mul_inv_cancel_left₀ hs.ne']
  · rw [rescaledChart_apply,h.centered,smul_zero]
  · intro i x hx
    have hx' := (rescaledChart_source hs χ).subset hx
    have he := laplacian_scale hs h.atlas hg hx' (coordinate_smooth h.atlas i) s⁻¹
    rw [h.harmonic i x hx',mul_zero] at he
    exact he
  · intro y hy v
    rw [rescaled_coefficients hs h.atlas g hy]
    exact h.comparison _ ((rescaledChart_target hs χ).subset hy) v
  · rw [hessianNorm_scale hs h.atlas]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.finite
  · rw [hessianNorm_scale hs h.atlas,← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hs.le) h.positive.le),
      mul_comm s⁻¹ r,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]
    exact h.bound

variable (hg)

private theorem radius_scale_le (hs : 0 < s) (ε : ℝ) (p : M) :
    ENNReal.ofReal s⁻¹ * radius hg ε p ≤ radius (rescaled_metric hg hs) ε p := by
  simp only [radius, ENNReal.mul_iSup]
  refine iSup_le fun r => iSup_le fun χ => iSup_le fun h => ?_
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hs).le]
  exact radius_ge _ (h.rescaled hs)

private theorem radius_congr {g' : BilinearField I M} {hg' : IsRiemannian I g'}
    (he : g' = g) (ε : ℝ) (p : M) : radius hg' ε p = radius hg ε p := by
  subst g'
  rfl

theorem radius_scale (hs : 0 < s) (ε : ℝ) (p : M) :
    radius (rescaled_metric hg hs) ε p = ENNReal.ofReal s⁻¹ * radius hg ε p := by
  refine le_antisymm ?_ (radius_scale_le hg hs ε p)
  have he : ((s⁻¹)^2)⁻¹ • ((s^2)⁻¹ • g) = g := by
    rw [smul_smul,inv_pow,inv_inv,mul_inv_cancel₀ (by positivity),one_smul]
  have h := radius_scale_le (rescaled_metric hg hs) (inv_pos.mpr hs) ε p
  rw [radius_congr hg he, inv_inv] at h
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).mp
  rwa [← mul_assoc,← ENNReal.ofReal_mul hs.le,mul_inv_cancel₀ hs.ne',ENNReal.ofReal_one,one_mul]

end Curvature.Harmonic
