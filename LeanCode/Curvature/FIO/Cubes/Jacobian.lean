import Curvature.FIO.Cubes.Comparison
import Curvature.Analysis.GlobalInverse
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Uniform comparison after freezing a frequency

Lemma 26.5 (`fio:cubes`). The affine phase gives the unitary inverse
at Y(x), times a scalar of modulus one. Use the actual determinant
of the smooth bijection to retain a lower bound independent of the
frozen frequency.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Cubes

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem determinant {Y : X → X} (hy : ContDiff ℝ ∞ Y)
    (hd : ∀ x, ‖fderiv ℝ Y x - ContinuousLinearMap.id ℝ X‖ ≤ 1/64) :
    Function.Bijective Y ∧ ∀ x, (1-1/64:ℝ)^3 ≤ |(fderiv ℝ Y x).det| ∧
      |(fderiv ℝ Y x).det| ≤ (1+1/64:ℝ)^3 := by
  let u := Y - id
  have he : id + u = Y := by unfold u; abel
  have hu : ContDiff ℝ ∞ u := hy.sub contDiff_id
  have hf (x) : ‖fderiv ℝ u x‖ ≤ 1/64 := by
    rw [show fderiv ℝ u x = _ from (((hy.differentiable (by simp) x).hasFDerivAt.sub
      (hasFDerivAt_id x)).fderiv)]
    exact hd x
  obtain ⟨Q,h₁,h₂,_,_,h₃,_⟩ := global_inverse hu (by norm_num) (by norm_num) hf
  rw [he] at h₁ h₂ h₃
  exact ⟨⟨h₁.injective,h₂.surjective⟩,fun x => (h₃ x).2⟩

theorem frozen_lower {Y : X → X} (hy : ContDiff ℝ ∞ Y)
    (hd : ∀ x, ‖fderiv ℝ Y x - ContinuousLinearMap.id ℝ X‖ ≤ 1/64)
    (f : D) (v : Scalar) (hv : ∀ᵐ x ∂volume, ‖v x‖ = ‖phase flat f (Y x)‖) :
    (15/16:ℝ) * ‖f.val‖ ≤ ‖v‖ := by
  obtain ⟨hb,hj⟩ := determinant hy hd
  have hD (x : X) (_ : x ∈ (univ : Set X)) :
      HasFDerivWithinAt Y (fderiv ℝ Y x) univ x :=
    (hy.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hD hb.1.injOn (fun y => ‖phase flat f y‖ ^ 2)
  rw [image_univ,hb.2.range_eq,setIntegral_univ,setIntegral_univ,
    energy_real (flat_ae f),frequency.symm.norm_map] at he
  have hm := (Lp.memLp v).norm.integrable_sq
  have h : ‖f.val‖ ^ 2 ≤ (1+1/64:ℝ)^3 * ‖v‖ ^ 2 := by
    rw [he,← energy_real (f := v) (g := v) .rfl,← integral_const_mul]
    refine integral_mono_of_nonneg
      (.of_forall fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (hm.const_mul _) ?_
    filter_upwards [hv] with x hx
    rw [hx,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hj x).2 (sq_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  nlinarith only [h,sq_nonneg ‖v‖]

end Curvature.FIO.Cubes
