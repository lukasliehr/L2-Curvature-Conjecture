import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# The Ricci norm in one coordinate system

`st:fd019-2:chart-bounds`. Compare the square integrals first, using
the full chart source. The tensor contributes the power 2 and the
volume density contributes 3/2. Restrict on the coordinate side and
enlarge on the intrinsic side without any extra loss.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {Λ : ℝ}

private theorem l2_sq {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    (f : α → V) (μ : Measure α) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

private theorem weighted_ricci (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : 1 ≤ Λ) (hc : Comparison g χ Λ) {y : X} (hy : y ∈ χ.target) :
    ‖RicciCoordinates.ricci (metricMatrix χ g) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (Λ ^ (7/2 : ℝ)) * (‖hg.tensorNorm (ricci hg (χ.symm y))‖ₑ ^ 2 *
        ENNReal.ofReal ((MetricCoordinates.fromAtlas hχ).density
          (EuclideanSpace.basisFun (Fin 3) ℝ) g y)) := by
  have hp := zero_lt_one.trans_le hΛ
  have hd := (determinant_comparison hg hχ hΛ hc hy).1
  have hb := ricci_matrix_sq hg hχ hΛ hc (χ.map_target hy)
  rw [χ.right_inv hy] at hb
  have he : Λ ^ 2 ≤ Λ ^ (7/2:ℝ) * √(metricMatrix χ g y).det := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [← Real.rpow_add hp, show (7/2:ℝ) + -(3/2) = 2 by norm_num, Real.rpow_two]
  rw [density_eq_sqrt_det hg hχ hy, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    Real.norm_eq_abs, sq_abs, mul_left_comm, mul_comm (hg.tensorNorm _ ^ 2)]
  exact ENNReal.ofReal_le_ofReal (hb.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _)))

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

private theorem chart_ricci_integral (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M) :
    ricciSize hg χ.source ^ 2 =
      ∫⁻ y in χ.target, ‖hg.tensorNorm (ricci hg (χ.symm y))‖ₑ ^ 2 *
        ENNReal.ofReal ((MetricCoordinates.fromAtlas hχ).density
          (EuclideanSpace.basisFun (Fin 3) ℝ) g y) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let f := fun x => ‖hg.tensorNorm (ricci hg x)‖ₑ ^ 2
  have hcont := continuousOn_univ.mp (hg.tensorNorm_regularOn (ricci_regular hg b.toBasis))
  have hm : Measurable f := hcont.measurable.enorm.pow_const (2:ℕ)
  have he := hg.lintegral_volumeMeasure b (MetricCoordinates.fromAtlas hχ)
    (hm.indicator χ.open_source.measurableSet) support_indicator_subset
  rw [ricciSize, l2_sq, ← lintegral_indicator χ.open_source.measurableSet]
  refine he.trans (setLIntegral_congr_fun χ.open_target.measurableSet ?_)
  intro y hy
  exact congrArg (· * _) (indicator_of_mem (χ.map_target hy) f)

/-- Compare with the intrinsic norm on any ambient set containing the
chart. Both sides are allowed to be infinite. -/
theorem coordinate_ricci_bound (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : 1 ≤ Λ) (hc : Comparison g χ Λ) {U : Set X} (hU : U ⊆ χ.target)
    {A : Set M} (hA : χ.source ⊆ A) :
    eLpNorm (RicciCoordinates.ricci (metricMatrix χ g)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (Λ ^ (7/4:ℝ)) * ricciSize hg A := by
  have hp := zero_lt_one.trans_le hΛ
  have hi : ricciSize hg χ.source ≤ ricciSize hg A :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hA)
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hU)).trans
    (le_trans ?_ (mul_le_mul_right hi _))
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, l2_sq, chart_ricci_integral hg hχ,
    ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hp.le,
    show (7/4:ℝ) * ↑(2:ℕ) = 7/2 by norm_num,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' χ.open_target.measurableSet fun _ hy => weighted_ricci hg hχ hΛ hc hy

end Curvature.Harmonic
