import Curvature.Harmonic.MetricChange.Basic
import Curvature.Harmonic.LimitBackground

/-!
# L² substitution under a chart restriction

For `st:fd019-3:metric-change`, take the derivative of the original
map on its open domain. No derivative of the chart inverse is needed
for this estimate, which also holds for empty chart domains.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

variable {K : ℝ} {Y : X → X} {χ : OpenPartialHomeomorph X X}

private theorem determinant_six (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, |A i j| ≤ K) : |A.det| ≤ 6 * K^3 := by
  have hK := (abs_nonneg _).trans (h 0 0)
  have ht (a b c : Fin 3) :
      |A 0 a * A 1 b * A 2 c| ≤ K^3 := by
    rw [abs_mul, abs_mul, pow_succ, sq]
    exact mul_le_mul (mul_le_mul (h 0 a) (h 1 b) (abs_nonneg _) hK)
      (h 2 c) (abs_nonneg _) (mul_nonneg hK hK)
  rw [Matrix.det_fin_three]
  have h₁ := (abs_sub _ _).trans (add_le_add (ht 0 1 2) (ht 0 2 1))
  have h₂ := (abs_sub _ _).trans (add_le_add h₁ (ht 1 0 2))
  have h₃ := (abs_add_le _ _).trans (add_le_add h₂ (ht 1 2 0))
  have h₄ := (abs_add_le _ _).trans (add_le_add h₃ (ht 2 0 1))
  exact ((abs_sub _ _).trans (add_le_add h₄ (ht 2 1 0))).trans_eq (by ring)

theorem determinant_bound (T : X →L[ℝ] X) (ht : ‖T‖ ≤ K) : |T.det| ≤ 6 * K^3 := by
  change |T.toLinearMap.det| ≤ _
  rw [← operator_matrixOf T, euclideanOperator_det]
  refine determinant_six _ fun i j => ?_
  have h := (PiLp.norm_apply_le (T (Sobolev.axis j)) i).trans
    (T.le_of_opNorm_le ht (Sobolev.axis j))
  rw [Sobolev.norm_axis, mul_one, Real.norm_eq_abs] at h
  exact h

private theorem l2_sq {E : Type*} [NormedAddCommGroup E] (f : X → E) (U : Set X) :
    eLpNorm f 2 (volume.restrict U) ^ 2 = ∫⁻ x in U, ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume.restrict U)
    (p := 2) two_ne_zero

/-- Substitution in the extended norm, with a bound depending only
on the operator norm of the forward derivative. -/
theorem substitution {E : Type*} [NormedAddCommGroup E]
    (hK : 0 ≤ K) (hy : EqOn Y χ χ.source) (hd : DifferentiableOn ℝ Y χ.source)
    (hb : ∀ x ∈ χ.source, ‖fderiv ℝ Y x‖ ≤ K) (f : X → E) :
    eLpNorm f 2 (volume.restrict χ.target) ≤ ENNReal.ofReal (Real.sqrt (6 * K^3)) *
      eLpNorm (fun x => f (Y x)) 2 (volume.restrict χ.source) := by
  have he := hy.image_eq.trans χ.image_source_eq_target
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, l2_sq, l2_sq,
    ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity),
    ← he, HarmonicBackground.open_substitution χ.open_source χ.open_source.measurableSet
      Subset.rfl hd (hy.injOn_iff.mpr χ.injOn),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' χ.open_source.measurableSet fun x hx =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (determinant_bound _ (hb x hx))) _

end Curvature.Harmonic.MetricChange
