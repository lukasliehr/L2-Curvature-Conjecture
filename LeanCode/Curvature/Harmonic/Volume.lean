import Curvature.Harmonic.Distance
import Curvature.Analysis.PositiveMatrix
import Curvature.Measure.BallVolume

/-!
# Volume and metric bounds inside a controlled coordinate chart

`sc:harmonic:chart-ball`. Integrate the positive square root of the
coordinate determinant over the full chart image. The inner and outer
radii and both powers of the comparison constant are explicit.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real
noncomputable section

namespace Curvature.Harmonic

open Atlas Chart
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {Q r : ℝ}

omit [IsManifold I ∞ M] in
theorem metric_quadratic (χ : OpenPartialHomeomorph M X) (g : BilinearField I M)
    (y v : X) : v.ofLp ⬝ᵥ metricMatrix χ g y *ᵥ v.ofLp = coefficients χ g y v v := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : b.equivFun.symm v.ofLp = v := by
    apply b.equivFun.symm_apply_eq.mpr
    ext i
    simp [b]
  rw [← gram_metricMatrix, gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  change coefficients χ g y (b.equivFun.symm v.ofLp) (b.equivFun.symm v.ofLp) = _
  rw [he]

theorem density_bounds (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hq : 1 ≤ Q) (hc : Comparison g χ Q) (y : X) (hy : y ∈ χ.target) :
    (√Q)⁻¹ ^ 3 ≤ (MetricCoordinates.fromAtlas hχ).density (EuclideanSpace.basisFun (Fin 3) ℝ) g y ∧
    (MetricCoordinates.fromAtlas hχ).density (EuclideanSpace.basisFun (Fin 3) ℝ) g y ≤ √Q ^ 3 := by
  have hp := zero_lt_one.trans_le hq
  have hB := ((coordinate_metric hg hχ).pos y hy)
  have he := (positive_matrix_bounds (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian)
    (inv_pos.mpr hp) ((inv_le_one_of_one_le₀ hq).trans hq)
    (fun z => by rw [metric_quadratic]; exact hc _ hy z)).2.1
  unfold MetricCoordinates.density
  rw [MetricCoordinates.fromAtlas_form hχ g hy]
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  rw [density_chart hg hχ hx, gram_metricMatrix]
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [pow_right_comm, inv_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hB.det_pos.le]
    exact he.1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hB.det_pos.le, pow_right_comm, Real.sq_sqrt hp.le]
    exact he.2

private theorem scale_ball {a : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ENNReal.ofReal (a ^ 3) * volume (ball (0 : X) (a * r)) =
      ENNReal.ofReal ((a ^ 2) ^ 3 * unitBallVolume 3 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    unitBallVolume_three]
  exact congrArg ENNReal.ofReal (by ring)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

omit [T2Space M] in
theorem volume_bounds (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hq : 1 ≤ Q) (hr : 0 < r) (hc : Comparison g χ Q)
    (hi : ball 0 (r / √Q) ⊆ χ.target) (ho : χ.target ⊆ ball 0 (√Q * r)) :
    ENNReal.ofReal (Q⁻¹ ^ 3 * unitBallVolume 3 * r ^ 3) ≤ volumeMeasure hg χ.source ∧
    volumeMeasure hg χ.source ≤ ENNReal.ofReal (Q ^ 3 * unitBallVolume 3 * r ^ 3) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := (MetricCoordinates.fromAtlas hχ).density b g
  have he : volumeMeasure hg χ.source = ∫⁻ y in χ.target, ENNReal.ofReal (D y) := by
    rw [volumeMeasure, hg.volumeMeasure_chart _ (MetricCoordinates.fromAtlas hχ)
      χ.open_source.measurableSet (show χ.source ⊆ χ.source from Subset.rfl)]
    change (∫⁻ y in χ '' χ.source, ENNReal.ofReal (D y)) = _
    rw [χ.image_source_eq_target]
  have hq' := zero_lt_one.trans_le hq
  have hp := Real.sqrt_pos.mpr hq'
  have hl := scale_ball (inv_pos.mpr hp) hr
  have hu := scale_ball hp hr
  rw [show (√Q)⁻¹ ^ 2 = Q⁻¹ by rw [inv_pow,Real.sq_sqrt hq'.le], inv_mul_eq_div] at hl
  rw [Real.sq_sqrt hq'.le] at hu
  rw [he, ← hl, ← hu]
  have hd := density_bounds hg hχ hq hc
  constructor
  · refine (mul_le_mul_right (measure_mono hi) _).trans ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono' χ.open_target.measurableSet
      fun y hy => ENNReal.ofReal_le_ofReal (hd _ hy).1
  · refine le_trans ?_ (mul_le_mul_right (measure_mono ho) _)
    rw [← setLIntegral_const]
    exact setLIntegral_mono' χ.open_target.measurableSet
      fun y hy => ENNReal.ofReal_le_ofReal (hd _ hy).2

theorem chart_ball (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hq : 1 ≤ Q) (hr : 0 < r) (hc : Comparison g χ Q) (hs : χ.source = hg.spatialBall p r)
    (hp : χ p = 0) (hk : IsCompact (closedBall hg p r)) :
    (∀ z ∈ χ.source, ‖χ z‖ ≤ √Q * (hg.edist p z).toReal) ∧
    ball 0 (r / √Q) ⊆ χ.target ∧ χ.target ⊆ ball 0 (√Q * r) ∧
    ENNReal.ofReal (Q⁻¹ ^ 3 * unitBallVolume 3 * r ^ 3) ≤ volumeMeasure hg (hg.spatialBall p r) ∧
    volumeMeasure hg (hg.spatialBall p r) ≤ ENNReal.ofReal (Q ^ 3 * unitBallVolume 3 * r ^ 3) ∧
    ∀ q ∈ χ.source, ∀ z ∈ χ.source, χ q ∈ ball 0 (r / (4 * √Q)) →
      χ z ∈ ball 0 (r / (4 * √Q)) →
      ENNReal.ofReal (‖χ q - χ z‖ / √Q) ≤ hg.edist q z ∧
        hg.edist q z ≤ ENNReal.ofReal (√Q * ‖χ q - χ z‖) := by
  have hq' := zero_lt_one.trans_le hq
  have hi := lower_inclusion hg hχ hq' hr hs hp (fun y hy v => (hc y hy v).2) hk
  have ho : χ.target ⊆ ball 0 (√Q * r) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := χ.surjOn hy
    rw [mem_ball, dist_zero_right]
    exact (upper_inclusion hg hχ hq' hc hs hp hz).2
  have hv := volume_bounds hg hχ hq hr hc hi ho
  rw [hs] at hv
  exact ⟨fun _ hz => (upper_inclusion hg hχ hq' hc hs hp hz).1, hi, ho, hv.1,hv.2,
    fun _ hx _ hy => chart_distance hg hχ hq' hr hc hs hp hi hx hy⟩

end Curvature.Harmonic
