import Curvature.Registration.SliceNorms
import Curvature.Registration.Threshold
import Curvature.Measure.ChartDensity

/-!
# Moment bounds in slice coordinates

In `st:fd034-2:tilted-k` and `st:fd034-2:boost-improvement` the
given bounds on the full leaves apply on the smaller ball as well.
Use the lower density estimate to transfer them to Lebesgue measure.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Curvature.Registration.TiltedK

open Harmonic (X volumeMeasure)

theorem enorm_moment {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (f : E → ℝ) {k : ℕ} (hk : k ≠ 0) :
    (∫⁻ x, ‖f x‖ₑ ^ k ∂μ) = eLpNorm f k μ ^ k := by
  have hn : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn (by finiteness),ENNReal.toReal_natCast,
    ← ENNReal.rpow_natCast,one_div,ENNReal.rpow_inv_rpow hr]
  simp only [ENNReal.rpow_natCast]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold 𝓘(ℝ,X) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {g : BilinearField 𝓘(ℝ,X) Y} (hg : IsRiemannian 𝓘(ℝ,X) g)
    (C : MetricCoordinates 𝓘(ℝ,X) Y) {M r : ℝ}
    (hM : 1 ≤ M) (hsub : ball (0:X) r ⊆ C.source)
    (hc : ∀ x ∈ ball (0:X) r, ∀ v, M⁻¹ * ‖v‖ ^ 2 ≤ C.form g x v v ∧
      C.form g x v v ≤ M * ‖v‖ ^ 2)
    {f : Y → ℝ} (hf : Measurable f) {k : ℕ} (hk : k ≠ 0)

include hM hsub hc hf hk

theorem chart_moment :
    (∫⁻ x in ball (0:X) r, ‖f (C.toFun x)‖ₑ ^ k) ≤
      ENNReal.ofReal (M ^ (3/2:ℝ)) * eLpNorm f k (volumeMeasure hg) ^ k := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := C.weighted b hg.toSmoothMetric
  let g' (y : Y) := ‖f y‖ₑ ^ k
  have hm : Measurable g' := hf.enorm.pow_const _
  have hx : ∫⁻ x in C.source, g' (C.toFun x) * ENNReal.ofReal (D.weight x) ≤
      ∫⁻ y, g' y ∂volumeMeasure hg := by
    refine (D.lintegral_localMeasure hm).symm.le.trans ?_
    have he : (volumeMeasure hg).restrict C.target = D.localMeasure :=
      hg.toSmoothMetric.volumeMeasure_restrict b C
    rw [← he]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hp := zero_lt_one.trans_le hM
  rw [← enorm_moment f hk]
  refine le_trans ?_ (mul_le_mul_right hx _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' measurableSet_ball
  intro x hx'
  have hl : M ^ (-(3:ℝ)/2) ≤ D.weight x :=
    (slice_chart_norms hg C (hsub hx') hM (hc x hx')).1.1
  have h₁ : 1 ≤ M ^ (3/2 : ℝ) * D.weight x := by
    rw [neg_div,Real.rpow_neg hp.le] at hl
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hp _)).mp hl
  have h₂ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (M ^ (3/2:ℝ)) * ENNReal.ofReal (D.weight x) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h₁
  rw [mul_left_comm]
  exact le_mul_of_one_le_right' h₂

theorem chart_integral {a : ℝ} (ha : 0 ≤ a)
    (hb : eLpNorm f k (volumeMeasure hg) ≤ ENNReal.ofReal a) :
    (∫ x in ball (0:X) r, f (C.toFun x) ^ k) ≤ M ^ (3/2:ℝ) * a^k := by
  have hp := zero_lt_one.trans_le hM
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp only [enorm_pow,ENNReal.ofReal_mul (by positivity : 0 ≤ M ^ (3/2:ℝ)),
    ENNReal.ofReal_pow ha]
  exact (chart_moment hg C hM hsub hc hf hk).trans (mul_le_mul_right (pow_le_pow_left' hb k) _)

end Curvature.Registration.TiltedK
