import Curvature.Harmonic.LimitNotation.Norms
import Curvature.Harmonic.LimitNotation.Charts
import Curvature.Harmonic.LimitNotation.Scaling
import Curvature.Harmonic.FixedChart.Inverse
import Curvature.Harmonic.InteriorHessian

/-!
# Conventions for the pointed harmonic atlas

Part 3, `st:harmonic-b:notation` (1)–(7).

* (1)–(3) retain `IsRiemannian.edist`, `IsRiemannian.spatialBall`,
  `Harmonic.closedBall`, `volumeMeasure`, `ricci`, `SmoothMetric.scalar`,
  `metricMatrix`, `Tensor.inChart`, `Chart.christoffel`, `IsHarmonicChart`,
  `hessianNorm` and `radius`, including `radius_empty`.
* (4) retains `Wkp`, `sumNorm`, `hilbert_sq` and `equivalent_norms` for the
  ordered weak arrays. The norm module gives strong convergence, the
  classical norms on the closure and the Borel tensor norms in (5).
* (6) is in the chart and scaling modules. The threshold in (7) below
  uses the Frobenius norm from the interior estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.LimitNotation

def δStar : ℝ := 1 / 2

def ε₁ : ℝ := min (1/20) (Real.log (1 + δStar/3))

theorem ε₁_pos : 0 < ε₁ := by
  apply lt_min (by norm_num)
  exact Real.log_pos (by norm_num [δStar])

theorem ε₁_le : ε₁ ≤ 1 / 20 := min_le_left _ _

theorem exp_bound {ε : ℝ} (he : ε ≤ ε₁) : Real.exp ε - 1 ≤ δStar / 3 := by
  have h := Real.exp_le_exp.mpr (he.trans (min_le_right _ _))
  rw [Real.exp_log (by norm_num [δStar] : 0 < 1 + δStar / 3)] at h
  linarith

/-- This includes the zero-tolerance endpoint. The matrix bounds use
the quadratic form order, with no componentwise order assumption. -/
theorem inverse_threshold {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ ε₁)
    {G : RicciCoordinates.Mat 3} (hs : G.IsSymm)
    (hb : ∀ v : X, Real.exp (-ε) * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ Real.exp ε * ‖v‖ ^ 2) :
    ‖G⁻¹ - 1‖ ≤ √3 * (Real.exp ε - 1) ∧ √3 * (Real.exp ε - 1) ≤ δStar := by
  have hc : RicciCoordinates.Comparable ⊤ (Real.exp ε) (fun _ => G) := by
    refine ⟨Real.one_le_exp hε, continuousOn_const, fun _ _ => hs, fun _ _ v => ?_⟩
    simpa only [Real.exp_neg] using hb v
  have hh := FixedChart.inverse_sub_one hc (x := 0) (mem_univ _)
  refine ⟨hh, ?_⟩
  have h : √3 ≤ 3 := Real.sqrt_le_iff.mpr (by norm_num)
  exact (mul_le_mul h (exp_bound he) (sub_nonneg.mpr (Real.one_le_exp hε))
    (by norm_num)).trans (by linarith)

end Curvature.Harmonic.LimitNotation
