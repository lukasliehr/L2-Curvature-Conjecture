import Curvature.Harmonic.Buffered.Volume
import Curvature.Harmonic.InteriorFirst
import Curvature.Harmonic.MetricChange.Substitution.Holder
import Curvature.Measure.RadialTail
import Curvature.Extension.Ball.Density.Shell

/-!
# Metric estimates on the two interior balls

For `st:fd036-1:buffered-chart-bounds` use the common term in the
scaled estimate and the exact volume of the smaller Euclidean ball.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Buffered

open RicciCoordinates (Mat Γ)
open Sobolev (axis Gradient)
open Extension.Ball.Density (D₁ D₂)
open DivCurl (arrayNorm arrayNorm_contract)

open Atlas (coefficients coordinateBasis)
local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => Initial.basis
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {ε r : ℝ}
    {hg : IsRiemannian I g} (hχ : χ ∈ maximalAtlas I ∞ M)
    (hk : Atlas.SmoothEntries b₀ k) {y : X}

def Ch := max 1 InteriorFirst.constant

theorem one_le_Ch : 1 ≤ Ch := le_max_left _ _

def G₀ (ε r : ℝ) := Ch * ε * r ^ (-1/2:ℝ)
def F₀ (ε r : ℝ) := (4 * π * (r/4)^3 / 3) ^ (1/12:ℝ) * G₀ ε r
def K₀ (P : ℝ) := 4 * √P
def D₀ (ε r P : ℝ) := 8 * (P + F₀ ε r * K₀ P)

theorem ball_power (hr : 0 < r) :
    MetricChange.ballPower (r/4) (1/12) = (4 * π * (r/4)^3 / 3) ^ (1/12:ℝ) := by
  rw [MetricChange.ballPower,← ENNReal.toReal_rpow,
    ← measureReal_def,(radial_tail (Or.inr rfl) (0:X) (div_pos hr (by norm_num))).1,
    unitBallVolume_three]
  ring_nf

theorem first_continuous {F : X → Mat 3} {U : Set X} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) :
    ContinuousOn (D₁ F) U :=
  fun _ hx => (Extension.Ball.Density.continuousAt_D₁
    (hf.contDiffAt (ho.mem_nhds hx))).continuousWithinAt

variable [T2Space M] (h : IsHarmonicChart hg p r ε χ) (hK : IsCompact (Harmonic.closedBall hg p r))
include h hK

theorem half_ball : Metric.closedBall (0:X) (r/2) ⊆ χ.target :=
  (closedBall_subset_ball (by linarith [h.positive] : r/2 < 9*r/10)).trans (h.nine_tenths hK)

theorem quarter_ball : ball (0:X) (r/4) ⊆ χ.target :=
  (ball_subset_ball (by linarith [h.positive] : r/4 ≤ r/2)).trans
    (ball_subset_closedBall.trans (half_ball h hK))

theorem close (hy : y ∈ χ.target) : ‖metricMatrix χ g y - 1‖ ≤ 2*ε :=
  ((h.interior_first hK).2.1 _ hy).1.trans ((h.interior_first hK).2.1 _ hy).2

theorem comparison : Comparison g χ 2 := by
  intro x hx v
  have hh := Finish.close_bounds (close h hK hx) v
  rw [metric_quadratic] at hh
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith [h.tolerance.2]) (sq_nonneg _)) hh.1,
    le_trans hh.2 (mul_le_mul_of_nonneg_right (by linarith [h.tolerance.2]) (sq_nonneg _))⟩

theorem metric_sum :
    eLpNorm (D₁ (metricMatrix χ g)) 6 (volume.restrict (ball 0 (r/4))) +
      eLpNorm (D₂ (metricMatrix χ g)) 2 (volume.restrict (ball 0 (r/2))) ≤ ENNReal.ofReal (G₀ ε r) :=
  (h.derivative_sum hK).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h.tolerance.1.le)
    (Real.rpow_pos_of_pos h.positive _).le))

theorem metric_four :
    eLpNorm (D₁ (metricMatrix χ g)) 4 (volume.restrict (ball 0 (r/4))) ≤ ENNReal.ofReal (F₀ ε r) := by
  have hm := ((first_continuous χ.open_target (smooth_metricMatrix hg h.atlas)).mono
    (quarter_ball h hK)).norm.aestronglyMeasurable (μ := volume) measurableSet_ball
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (4:ℝ≥0∞) ≤ 6) hm
  rw [eLpNorm_norm,eLpNorm_norm,show 1 / (4:ℝ≥0∞).toReal - 1 / (6:ℝ≥0∞).toReal = 1/12 by norm_num] at H
  have he := MetricChange.measure_power (Subset.refl (ball (0:X) (r/4)))
    (by norm_num : (0:ℝ) ≤ 1/12)
  rw [ball_power h.positive] at he
  refine H.trans ((mul_le_mul' (le_self_add.trans (metric_sum h hK)) he).trans_eq ?_)
  have hr := h.positive
  rw [F₀,ENNReal.ofReal_mul (by positivity),mul_comm]

end Curvature.Harmonic.Buffered
