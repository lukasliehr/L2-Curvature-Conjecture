import Curvature.Analysis.PositiveMatrix
import Curvature.Geometry.InverseMetric
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Measure.ChartDensity.Euclidean
import Curvature.Measure.Divergence.Weight
import Curvature.Tensor.MetricField

/-!
# A metric on Euclidean space in its Cartesian matrix

For `st:fm145-1:coordinate-density`. In every dimension the Gram matrix of a metric
on `ℝᵈ` has the determinant and inverse bounds of its comparison with the Euclidean
form. The metric volume is the square root of its determinant times Lebesgue measure.
-/

open Filter MeasureTheory Set Module Matrix
open scoped ENNReal ContDiff Manifold Matrix Real
noncomputable section

namespace Curvature.CoordinateDensity

abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev basis (d : ℕ) : OrthonormalBasis (Fin d) ℝ (X d) := EuclideanSpace.basisFun (Fin d) ℝ

variable {d : ℕ}

/-- The comparison `C⁻¹ δ ≤ h ≤ C δ` of quadratic forms at every point. -/
def Comparable (h : BilinearField (𝓡 d) (X d)) (C : ℝ) : Prop :=
  ∀ y v : X d, C⁻¹ * ‖v‖ ^ 2 ≤ h y v v ∧ h y v v ≤ C * ‖v‖ ^ 2

/-- The value at one point as a bilinear form on the model space. -/
def form (h : BilinearField (𝓡 d) (X d)) (y : X d) : Chart.Form (X d) := h y

/-- The Cartesian matrix `h y eᵢ eⱼ`. -/
def matrix (h : BilinearField (𝓡 d) (X d)) (y : X d) : Matrix (Fin d) (Fin d) ℝ :=
  Chart.gram (form h y) (basis d).toBasis

/-- The density `√(det h)`. -/
def density (h : BilinearField (𝓡 d) (X d)) (y : X d) : ℝ := √(matrix h y).det

variable (h : BilinearField (𝓡 d) (X d)) {C : ℝ}

theorem matrix_apply (y : X d) (i j : Fin d) :
    matrix h y i j = h y (EuclideanSpace.single i 1 : X d) (EuclideanSpace.single j 1 : X d) := by
  simp only [matrix, Chart.gram_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

theorem quadratic (y v : X d) : v.ofLp ⬝ᵥ matrix h y *ᵥ v.ofLp = h y v v := by
  have he : (basis d).toBasis.equivFun.symm v.ofLp = v := by
    apply (basis d).toBasis.equivFun.symm_apply_eq.mpr
    ext i
    simp
  rw [matrix, Chart.gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec, he]
  rfl

variable {h}

theorem sqrt_pow (hC : 0 < C) (n : ℕ) : √(C ^ n) = C ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hC.le, mul_one_div]

/-- The density bounds and the two-sided comparison of the inverse form on covectors. -/
theorem matrix_bounds (hs : ∀ y u v, h y u v = h y v u) (hC : 1 ≤ C) (hb : Comparable h C)
    (y : X d) :
    (C ^ (-(d : ℝ) / 2) ≤ density h y ∧ density h y ≤ C ^ ((d : ℝ) / 2)) ∧
    ∀ ξ : X d, C⁻¹ * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (matrix h y)⁻¹ *ᵥ ξ.ofLp ∧
      ξ.ofLp ⬝ᵥ (matrix h y)⁻¹ *ᵥ ξ.ofLp ≤ C * ‖ξ‖ ^ 2 := by
  have hp := zero_lt_one.trans_le hC
  have hm : (matrix h y).IsSymm := Matrix.IsSymm.ext fun i j => by
    rw [matrix_apply, matrix_apply]
    exact hs _ _ _
  obtain ⟨-, ⟨hl, hu⟩, hi⟩ := positive_matrix_bounds hm (inv_pos.mpr hp)
    ((inv_le_one_of_one_le₀ hC).trans hC) fun v => by rw [quadratic]; exact hb y v
  rw [inv_inv] at hi
  refine ⟨⟨?_, (Real.sqrt_le_sqrt hu).trans_eq (sqrt_pow hp d)⟩, hi⟩
  rw [neg_div, Real.rpow_neg hp.le, ← sqrt_pow hp, ← Real.sqrt_inv, ← inv_pow]
  exact Real.sqrt_le_sqrt hl

theorem density_pos (hs : ∀ y u v, h y u v = h y v u) (hC : 1 ≤ C) (hb : Comparable h C)
    (y : X d) : 0 < density h y :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) _).trans_le (matrix_bounds hs hC hb y).1.1

private theorem identity_chart (y : X d) : chartMetric (𝓡 d) h (0 : X d) y = form h y := by
  have hi (p : X d) : chartD (𝓡 d) (0 : X d) p = ContinuousLinearMap.id ℝ (X d) := by
    rw [chartD, extChartAt_model_space_eq_id]
    exact mfderiv_id
  ext v w
  rw [chartMetric_apply]
  simp only [hi]
  change h y ((ContinuousLinearMap.id ℝ (X d)).inverse v)
    ((ContinuousLinearMap.id ℝ (X d)).inverse w) = _
  rw [ContinuousLinearMap.inverse_id]
  rfl

section Smooth

variable (hh : IsRiemannian (𝓡 d) h)
include hh

/-- The components of a smooth metric in the identity chart. -/
theorem metric_on : Chart.IsMetricOn (form h) univ := by
  have he : Atlas.coefficients (chartAt (X d) (0 : X d)) h = form h := by
    funext y
    exact (chartMetric_eq_coefficients h 0 (show y ∈ (chartAt (X d) (0 : X d)).target from
      mem_univ y)).symm.trans (identity_chart y)
  rw [← he]
  exact hh.chart_metric (IsManifold.chart_mem_maximalAtlas (I := 𝓡 d) (n := ∞) (0 : X d))

theorem density_eq (y : X d) : density h y = metricDensity (basis d) (form h y) :=
  (metricDensity_of_positive _ (hh.symm y) (hh.positive y)).symm

theorem density_smooth : ContDiff ℝ ∞ (density h) := by
  rw [show density h = metricDensity (basis d) ∘ form h from funext (density_eq hh)]
  exact contDiffOn_univ.mp ((metric_on hh).density_smooth _)

/-- The metric volume of `ℝᵈ` in its global chart. -/
theorem volume_eq : hh.volumeMeasure (basis d) =
    volume.withDensity fun y => ENNReal.ofReal (density h y) := by
  let D := hh.preferredChart (basis d) 0
  have hc : D.target = univ := by
    change (extChartAt (𝓡 d) (0 : X d)).source = univ
    rw [extChartAt_model_space_eq_id]
    rfl
  have hw (y) : D.weight y = density h y := by
    change metricDensity (basis d) ((MetricCoordinates.preferred (𝓡 d) (0 : X d)).form h y) = _
    rw [MetricCoordinates.preferred_form _ _ _ (by rw [extChartAt_model_space_eq_id]; trivial),
      identity_chart, density_eq hh]
  ext B hB
  have hμ : (hh.volumeMeasure (basis d)).restrict D.target = D.localMeasure :=
    hh.volumeMeasure_preferred (basis d) 0
  have hx : D.invFun = id := by
    change ⇑(extChartAt (𝓡 d) (0 : X d)) = id
    rw [extChartAt_model_space_eq_id]
    rfl
  rw [DensityChart.measure_chart hμ hB (by rw [hc]; exact subset_univ _), hx, image_id,
    withDensity_apply _ hB]
  simp only [hw]

end Smooth

end Curvature.CoordinateDensity
