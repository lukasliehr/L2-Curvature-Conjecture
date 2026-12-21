import Curvature.Terminal.Cap.Constraints.Arrays
import Curvature.Terminal.Cap.Constraints.Scale
import Curvature.Terminal.Cap.Constraints.Divergence
import Curvature.Harmonic.LimitNotation.Scaling
import Curvature.Harmonic.SmallBalls.Dilation

/-!
# Admissible Cartesian data at the harmonic cap

Lemma 125.6 (`st:fd188-1:cap-data`). The whole open target of
the original chart is a neighbourhood of the closed unit ball.
All three constraints hold there at the specified scale. The input
norm below uses the same matrix fields on the open unit ball.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Cap

open Harmonic (X metricMatrix smooth_metricMatrix coordinate_metric)
open Extension.Classical (Matrix3 Spatial metricTrace divergence normKsq scalarCurvature christoffel)
open Extension.Radial (partial₁)
open Atlas (coordinateBasis)

local notation "I" => 𝓘(ℝ,X)

open Extension.Classical (Data matrixField unitBall_subset)
open Harmonic.LimitNotation (rescaled_metric)
open Weighted (unweightedNorm)

variable (D : MaximalData) {r : ℝ} (hr : 0 < r)
    {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas I ∞ D.M)

private theorem scaled_matrix (χ : OpenPartialHomeomorph D.M X) (k : BilinearField I D.M)
    (a : ℝ) : metricMatrix χ (a • k) = a • metricMatrix χ k :=
  funext (Harmonic.SmallBalls.metric_smul χ k a)

include hχ in
theorem scaled_second_smooth :
    ContDiffOn ℝ ∞ (metricMatrix χ (r⁻¹ • D.k)) χ.target := by
  rw [scaled_matrix]
  exact contDiffOn_const.smul (Harmonic.Buffered.smooth_k hχ D.regular)

include hχ hr in
theorem scaled_constraints {x : X} (hx : x ∈ χ.target) :
    let G := metricMatrix χ ((r^2)⁻¹ • D.g)
    let K := metricMatrix χ (r⁻¹ • D.k)
    metricTrace G K x = 0 ∧ divergence partial₁ G K x = 0 ∧
      scalarCurvature partial₁ G x = normKsq G K x := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  obtain ⟨ht,hd,hs⟩ := D.constraints p
  dsimp only
  rw [scaled_matrix,scaled_matrix,trace_scale hr,divergence_scale hr,scalar_scale hr,norm_scale hr,
    chart_trace D hχ hp,chart_scalar D hχ hp,chart_norm D hχ hp,ht,hs,mul_zero]
  have hdiv : divergence partial₁ (metricMatrix χ D.g) (metricMatrix χ D.k) (χ p) = 0 := by
    ext j
    rw [chart_divergence D hχ hp,hd]
    rfl
  rw [hdiv,smul_zero]
  exact ⟨rfl,rfl,rfl⟩

variable (hB : closedBall (0:X) 1 ⊆ χ.target)

/-- The datum for the selected extension. The symmetric fields are the
actual rescaled coefficients, including the sign of the physical k. -/
def data : Data where
  domain := ⟨χ.target,χ.open_target⟩
  contains := hB
  g := symmetricField _ (symmetric D _ (rescaled_metric D.metric hr).symm χ)
  k := symmetricField (metricMatrix χ (r⁻¹ • D.k))
    (symmetric D _ (fun p u v => congrArg (r⁻¹ * ·) (D.symmetric p u v)) χ)
  g_smooth := symmetricField_smooth _ (smooth_metricMatrix (rescaled_metric D.metric hr) hχ)
  k_smooth := symmetricField_smooth _ (scaled_second_smooth (r := r) D hχ)
  positive := (coordinate_metric (rescaled_metric D.metric hr) hχ).pos
  trace_zero := fun _ hx => (scaled_constraints D hr hχ (hB (unitBall_subset hx))).1
  div_zero := fun _ hx => (scaled_constraints D hr hχ (hB (unitBall_subset hx))).2.1
  scalar := fun _ hx => (scaled_constraints D hr hχ (hB (unitBall_subset hx))).2.2

theorem data_metric : matrixField (data D hr hχ hB).g = metricMatrix χ ((r^2)⁻¹ • D.g) := rfl

theorem data_second : matrixField (data D hr hχ hB).k = metricMatrix χ (r⁻¹ • D.k) := rfl

theorem data_delta :
    (data D hr hχ hB).δ =
      unweightedNorm (Weighted.ball 1) 2 (metricMatrix χ ((r^2)⁻¹ • D.g) - 1) +
      unweightedNorm (Weighted.ball 1) 1 (metricMatrix χ (r⁻¹ • D.k)) :=
  delta_matrix (data D hr hχ hB)

end Curvature.Terminal.Cap
