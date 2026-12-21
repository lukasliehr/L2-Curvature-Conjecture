import Curvature.Harmonic.PositiveRadius.Charts
import Curvature.Harmonic.RadiusProperties
import Curvature.Harmonic.Finish

/-!
# Positivity of the harmonic radius of a smooth metric

Proposition 17.25 (`sc:harmonic:positive-radius`). Apply the perturbative
theorem at a possibly smaller tolerance and one sufficiently small scale,
then use the radius scaling identity for the original metric.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

open LimitNotation
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {r ε δ : ℝ} {p : M}
    {χ : OpenPartialHomeomorph M X}

theorem IsHarmonicChart.mono_tolerance (h : IsHarmonicChart hg p r δ χ)
    (he : ε ∈ Ioo (0:ℝ) (1/10)) (hδε : δ ≤ ε) : IsHarmonicChart hg p r ε χ := by
  refine ⟨h.positive,he,h.atlas,h.source,h.centered,h.harmonic,?_,h.finite,
    h.bound.trans (ENNReal.ofReal_le_ofReal hδε)⟩
  intro y hy v
  obtain ⟨hl,hu⟩ := h.comparison y hy v
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hδε))
    (sq_nonneg _)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδε) (sq_nonneg _))⟩

theorem positive_radius [T2Space M] (hg : IsRiemannian I g)
    (he : ε ∈ Ioo (0:ℝ) (1/10)) (p : M) : 0 < radius hg ε p := by
  obtain ⟨s,x,hs,_,hx,_,ht⟩ := PositiveRadius.charts hg p
  have hδ : min ε ε₁ ∈ Ioc (0:ℝ) ε₁ := ⟨lt_min he.1 ε₁_pos,min_le_right _ _⟩
  have h := finish_chart (M := fun _ => M) (g := fun n => ((s n)^2)⁻¹ • g)
    (fun n => rescaled_metric hg (hs n)) (fun _ => p) hδ x (.of_forall hx) ht
  obtain ⟨n,z,hz⟩ := h.exists
  have hp := radius_ge _ (hz.mono_tolerance he (min_le_left _ _))
  rw [radius_scale hg (hs n)] at hp
  by_contra! h₀
  rw [nonpos_iff_eq_zero.mp h₀,mul_zero] at hp
  exact (by positivity : 0 < ENNReal.ofReal (5/2)).not_ge hp

end Curvature.Harmonic
