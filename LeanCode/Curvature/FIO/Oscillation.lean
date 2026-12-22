import Curvature.FIO.Oscillation.Comparison
import Curvature.FIO.Branch.Sharp
import Curvature.FIO.Branch.Regularity

/-!
# The scalar Gram kernel and compact tests

Lemma 26.4 (`fio:oscillation`). Both bounds are uniform over the two
signs and all scales, including the uncut branch. The kernel is zero
on the excluded axes. The test formula also holds at frequency zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.PhaseExponential (e)
open Initial.Differentiate (normalization)

variable (d : Data) (χ : X → ℝ)

open scoped Real

theorem gram_formula (σ : Sign) (N : Scale) {ξ ζ : X} (hξ : ξ ≠ 0) (hζ : ζ ≠ 0) :
    d.gram χ σ N ξ ζ = (((2 * π)^(-3:ℝ) : ℝ) : ℂ) * ∫ x, (χ x : ℂ) *
      (e (d.Φ σ N x ξ - d.Φ σ N x ζ) - e ⟪x,ξ-ζ⟫) := by
  have he : normalization^2 = (2 * π)^(-3:ℝ) := by
    rw [normalization,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [d.gram_eq χ σ N hξ hζ,← Complex.ofReal_pow,he]

theorem gram_bound (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Sign) (N : Scale) (ξ ζ : X),
      ‖d.gram χ σ N ξ ζ‖ ≤ C * ((1+‖ξ-ζ‖)^7)⁻¹ :=
  d.gram_bound_of_estimates χ d.x_diff_bound d.spatial_diff_bound hχ hk

theorem test_bound {u : X → ℂ} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Sign) (N : Scale) (ξ : X),
      ‖d.testIntegral σ N u ξ‖ ≤ C * ((1+‖ξ‖)^7)⁻¹ :=
  d.test_bound_of_estimates d.x_diff_bound d.spatial_diff_bound hu hk

end Curvature.FIO.Branch.Data
