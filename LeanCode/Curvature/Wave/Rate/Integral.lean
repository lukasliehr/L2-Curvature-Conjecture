import Curvature.Wave.Background.Norms
import Curvature.Wave.System.Basic

/-!
# Cauchy–Schwarz on the open spatial ball

For Proposition 18.8(1) (`sc:wave:finite-propagation`) continuity on
the closed ball suffices to obtain integrability on the open ball. The
integrals below use the original representatives, with no regularity
hypothesis outside the ball.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {x₀ : Eucl d} {r : ℝ}

private theorem memLp_ball_of_continuousOn {H : Type*} [NormedAddCommGroup H] {f : Eucl d → H}
    (hf : ContinuousOn f (closedBall x₀ r)) :
    MemLp f 2 (volume.restrict (ball x₀ r)) := by
  refine (memLp_two_iff_integrable_sq_norm
    ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)).mpr ?_
  exact ((hf.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

private theorem toLp_norm_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : Eucl d → H} {μ : Measure (Eucl d)} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Pair the source length with the square root of the weighted density. -/
theorem integral_norm_mul_sqrt {f : Eucl d → Eucl q} {e : Eucl d → ℝ}
    (hf : ContinuousOn f (closedBall x₀ r)) (he : ContinuousOn e (closedBall x₀ r))
    (hpos : ∀ x ∈ ball x₀ r, 0 ≤ e x) :
    IntegrableOn (fun x => ‖f x‖ * Real.sqrt (e x)) (ball x₀ r) ∧
    (∫ x in ball x₀ r, ‖f x‖ * Real.sqrt (e x)) ≤
      Real.sqrt (∫ x in ball x₀ r, ‖f x‖ ^ 2) * Real.sqrt (∫ x in ball x₀ r, e x) := by
  obtain ⟨_, _, hi, h⟩ := square_integrable_pair (memLp_ball_of_continuousOn hf)
    (memLp_ball_of_continuousOn he.sqrt)
  rw [toLp_norm_sqrt, toLp_norm_sqrt] at h
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hi h
  have heq : (∫ x in ball x₀ r, Real.sqrt (e x) ^ 2) = ∫ x in ball x₀ r, e x :=
    setIntegral_congr_fun measurableSet_ball fun x hx => Real.sq_sqrt (hpos x hx)
  rw [heq] at h
  exact ⟨hi, h⟩

end Curvature.Wave
