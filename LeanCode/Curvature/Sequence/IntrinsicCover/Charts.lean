import Curvature.Harmonic.SmallBalls
import Curvature.Calculus.ScalarBound
import Curvature.Sequence.CoverChart

/-!
# A uniform cover chart from the low intrinsic data

For `st:a2-initial-jets:cover`, the scalar constraint supplies the
fourth-power size. Compare the completed and Borel norms on the
given smooth representatives before applying the small-ball result.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Sequence.IntrinsicCover

open Harmonic (X volumeMeasure metricMatrix ricciSize)
open Harmonic.Buffered (nabla)
open Harmonic.SmallBalls (small_balls metric_smul)
open CoverChart (δ delta_pos)

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B v r : ℝ}

def budget (B : ℝ) := (1 + √3) * B

def r₀ (B : ℝ) (hv : 0 < v) :=
  min 1 (Harmonic.SmallBalls.radius (budget B) hv delta_pos 24)

theorem budget_nonneg (hB : 0 ≤ B) : 0 ≤ budget B := by unfold budget; positivity

theorem radius (hB : 0 ≤ B) (hv : 0 < v) : r₀ B hv ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (Harmonic.SmallBalls.radius_pos (budget_nonneg hB) hv delta_pos
    (by norm_num)), min_le_left _ _⟩

theorem completed_low (D : MaximalData) :
    D.metric.tensorLp b₀ 2 univ (D.metric.ricciJetTensor 0) +
      D.metric.tensorLp b₀ 2 univ (nabla D.metric D.k) = D.P 0 := by
  have h := D.metric.covJets_regular D.k_regular.coarea 1
  rw [IsRiemannian.covJets_succ, IsRiemannian.covJets_zero] at h
  rw [D.metric.tensorLp_two_eq_tensorL2 (D.metric.regular_ricciJetTensor
    (chartExtensions_of_smooth contMDiff_id) Initial.basis 0),
    nabla, D.metric.tensorLp_two_eq_tensorL2 h, D.P_zero]

theorem low_bound (hB : 0 ≤ B) (D : MaximalData) (hlow : D.P 0 ≤ ENNReal.ofReal B) :
    ricciSize D.metric univ +
      eLpNorm (fun z => D.metric.tensorNorm (nabla D.metric D.k z)) 2 (volumeMeasure D.metric) +
      eLpNorm (fun z => D.metric.tensorNorm (Tensor.ofFormField D.k z)) 4 (volumeMeasure D.metric) ^ 2 ≤
        ENNReal.ofReal (budget B) := by
  have hk := D.scalar_bound
  rw [IsRiemannian.tensorLp, IsRiemannian.scalarLp_univ] at hk
  have hc := D.metric.continuous_tensorNorm_regular D.k_regular.coarea
  have he := eLpNorm_completion_eq (μ := volumeMeasure D.metric) hc.aestronglyMeasurable 4
  erw [he] at hk
  rw [← D.metric.tensorL2_ricci]
  change D.metric.tensorL2 (D.metric.ricciJetTensor 0) + D.metric.tensorL2 (nabla D.metric D.k) + _ ≤ _
  rw [nabla, ← D.P_zero, budget, add_mul, one_mul, ENNReal.ofReal_add hB (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  exact add_le_add hlow (hk.trans (mul_le_mul_right hlow _))

theorem chart (hB : 0 ≤ B) (hv : 0 < v) (D : MaximalData)
    (hvol : ENNReal.ofReal v ≤ volumeRadius D.metric 1)
    (hlow : D.P 0 ≤ ENNReal.ofReal B) (hr : r ∈ Ioc (0:ℝ) (r₀ B hv)) (p : D.M) :
    Nonempty (CoverChart D.metric p r) := by
  obtain ⟨χ,hχ⟩ := small_balls (budget_nonneg hB) hv delta_pos (by norm_num : (4:ℝ) ≤ 24)
    D.metric D.regular D.complete hvol (low_bound hB D hlow) p hr.1 (le_min_iff.mp hr.2).2
  refine ⟨⟨D.complete, ⟨hr.1, (le_min_iff.mp hr.2).1⟩, χ, hχ.chart, hχ.center, hχ.origin,
    hχ.target, ?_, ?_⟩⟩
  · intro x hx w
    have hh := hχ.comparison x hx w
    rw [metric_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hh
    exact hh
  · simpa only [show (24:ℝ) / 2 = 12 by norm_num] using hχ.balls

end Curvature.Sequence.IntrinsicCover
