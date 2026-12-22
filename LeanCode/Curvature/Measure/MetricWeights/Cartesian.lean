import Curvature.Calculus.DeterminantComparison
import Curvature.Elliptic.DifferenceQuotient.Energy
import Curvature.Measure.ChartDensity.Euclidean
import Curvature.Tensor.MetricField

/-!
# Cartesian volume and the metric operators

For `st:fd039-1:metric-weights`, identify the Borel metric volume in
the identity chart with the prescribed density times Lebesgue measure.
Use the same quadratic bounds for the matrix and its inverse.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Real RealInnerProductSpace
noncomputable section

namespace Curvature.MetricWeights

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable (g : BilinearField I X)

/-- The quadratic comparison in the original Cartesian labels. -/
def Comparable (Q : ℝ) : Prop :=
  ∀ x v : X, Q⁻¹ * ‖v‖^2 ≤ g x v v ∧ g x v v ≤ Q * ‖v‖^2

def matrix (x : X) := Chart.gram (g x : Chart.Form X) (b₃).toBasis

def weight (x : X) : ℝ := √(matrix g x).det

def measure : Measure X := volume.withDensity fun x => ENNReal.ofReal (weight g x)

theorem quadratic (x v : X) : v.ofLp ⬝ᵥ matrix g x *ᵥ v.ofLp = g x v v := by
  have he : (b₃).toBasis.equivFun.symm v.ofLp = v := by
    apply (b₃).toBasis.equivFun.symm_apply_eq.mpr
    ext i
    simp
  rw [matrix, Chart.gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec, he]
  rfl

private theorem identity_chart (x : X) : chartMetric I g 0 x = (g x : Chart.Form X) := by
  have hi (p : X) : chartD I 0 p = ContinuousLinearMap.id ℝ X := by
    rw [chartD, extChartAt_model_space_eq_id]
    exact mfderiv_id
  ext v w
  rw [chartMetric_apply]
  simp only [hi]
  change g x ((ContinuousLinearMap.id ℝ X).inverse v)
    ((ContinuousLinearMap.id ℝ X).inverse w) = _
  rw [ContinuousLinearMap.inverse_id]
  rfl

variable {g} (hg : IsRiemannian I g) {Q : ℝ}

include hg

theorem metric_on : Chart.IsMetricOn (fun x => (g x : Chart.Form X)) univ := by
  have he : Atlas.coefficients (chartAt X (0 : X)) g = fun x => (g x : Chart.Form X) := by
    funext x
    exact (chartMetric_eq_coefficients g 0 (show x ∈ (chartAt X (0 : X)).target from
      mem_univ x)).symm.trans (identity_chart g x)
  rw [← he]
  exact hg.chart_metric (chart_mem_maximalAtlas («I» := I) (n := ∞) (0 : X))

theorem matrix_continuous (i j : Fin 3) : Continuous (fun x => matrix g x i j) := by
  simp only [matrix, Chart.gram_apply]
  exact ((contDiffOn_univ.mp (metric_on hg).smooth).continuous.clm_apply
    continuous_const).clm_apply continuous_const

theorem inverse_continuous (i j : Fin 3) : Continuous (fun x => (matrix g x)⁻¹ i j) :=
  (contDiffOn_univ.mp ((metric_on hg).smooth_inverse_entry (b₃).toBasis i j)).continuous

theorem weight_continuous : Continuous (weight g) := by
  refine Continuous.sqrt ?_
  simp only [Matrix.det_apply']
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_finsetProd _ fun _ _ => matrix_continuous hg _ _)

theorem volume_eq : hg.volumeMeasure b₃ = measure g := by
  let C := hg.preferredChart b₃ 0
  have hc : C.target = univ := by
    change (extChartAt I (0:X)).source = univ
    rw [extChartAt_model_space_eq_id]
    rfl
  have hw (y) : C.weight y = weight g y := by
    change metricDensity b₃ ((MetricCoordinates.preferred I 0).form g y) = _
    rw [MetricCoordinates.preferred_form _ _ _ (by rw [extChartAt_model_space_eq_id]; trivial),
      identity_chart, metricDensity_of_positive _ (hg.symm y) (hg.positive y)]
    rfl
  ext B hB
  have hμ : (hg.volumeMeasure b₃).restrict C.target = C.localMeasure :=
    hg.volumeMeasure_preferred b₃ 0
  have hx : C.invFun = id := by
    change ⇑(extChartAt I (0:X)) = id
    rw [extChartAt_model_space_eq_id]
    rfl
  rw [DensityChart.measure_chart hμ hB (by rw [hc]; exact subset_univ _), hx, image_id,
    measure, withDensity_apply _ hB]
  simp only [hw]

theorem matrix_bounds (hQ : 1 ≤ Q) (h : Comparable g Q) (x : X) :
    Q ^ (-(3:ℝ)/2) ≤ weight g x ∧ weight g x ≤ Q ^ (3/2:ℝ) ∧
    ‖euclideanOperator (matrix g x)‖ ≤ Q ∧ ‖euclideanOperator (matrix g x)⁻¹‖ ≤ Q := by
  have hp := zero_lt_one.trans_le hQ
  have hi := inv_pos.mpr hp
  have hle := (inv_le_one_of_one_le₀ hQ).trans hQ
  have hs : (matrix g x).IsSymm := Matrix.IsSymm.ext fun _ _ => hg.symm _ _ _
  let bound (A : Matrix (Fin 3) (Fin 3) ℝ) := ∀ v : X,
    Q⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ Q * ‖v‖^2
  have op {A : Matrix (Fin 3) (Fin 3) ℝ} (ha : A.IsSymm) (hb : bound A) :
      ‖euclideanOperator A‖ ≤ Q := by
    apply ContinuousLinearMap.opNorm_le_bound _ hp.le
    refine Elliptic.DifferenceQuotient.matrix_bound ha hi hle (fun v => ?_)
    rw [real_inner_comm]
    simpa only [matrix_form_inner] using! hb v
  have hb : bound (matrix g x) := fun v => by rw [quadratic]; exact h x v
  obtain ⟨hl,hu⟩ := (DeterminantComparison.bounds hs hQ hb).2.2
  refine ⟨hl, hu, op hs hb, op hs.inv ?_⟩
  have h' := (positive_matrix_bounds hs hi hle hb).2.2
  rw [inv_inv] at h'
  exact h'

end Curvature.MetricWeights
