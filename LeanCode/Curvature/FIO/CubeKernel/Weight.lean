import Curvature.FIO.Coupled.Fourier
import Curvature.Sobolev.Seminorm

/-!
# The Gram majorant and its first moment

For `fio:cubes`, one power-six integral controls both the unweighted
and the distance-weighted kernels in dimension three.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.FIO.CubeKernel

def weight (C : ℝ) (v : X) := C * (1 + ‖v‖) ^ (-7:ℝ)

theorem weight_eq (C : ℝ) (v : X) : weight C v = C * ((1 + ‖v‖)^7)⁻¹ := by
  rw [weight,Real.rpow_neg (by positivity)]
  norm_cast

theorem weight_continuous (C : ℝ) : Continuous (weight C) :=
  continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
    fun v => Or.inl (show (1:ℝ) + ‖v‖ ≠ 0 by positivity))

theorem weight_measurable (C : ℝ) : Measurable (weight C) :=
  (weight_continuous C).measurable

theorem weight_nonneg {C : ℝ} (hC : 0 ≤ C) (v : X) : 0 ≤ weight C v := by
  unfold weight
  positivity

theorem power_six : Integrable (fun v : X => (1 + ‖v‖)^(-6:ℝ)) := by
  convert! Sobolev.testConstant_integrable (d := 3) using 1
  norm_num

theorem both_le (C : ℝ) (v : X) :
    ‖weight C v‖ ≤ |C| * (1 + ‖v‖)^(-6:ℝ) ∧
    ‖‖v‖ * weight C v‖ ≤ |C| * (1 + ‖v‖)^(-6:ℝ) := by
  have he : |C| * (1 + ‖v‖)^(-6:ℝ) = (1 + ‖v‖) * ‖weight C v‖ := by
    rw [weight,norm_mul,Real.norm_eq_abs C,Real.norm_of_nonneg (Real.rpow_nonneg
      (by positivity : 0 ≤ 1 + ‖v‖) _),mul_left_comm,mul_comm (1 + ‖v‖),
      ← Real.rpow_add_one (show (1:ℝ) + ‖v‖ ≠ 0 by positivity)]
    norm_num
  rw [he,norm_mul,norm_norm]
  exact ⟨le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)),
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)⟩

theorem weight_integrable (C : ℝ) : Integrable (weight C) :=
  (power_six.const_mul |C|).mono' (weight_continuous C).aestronglyMeasurable
    (.of_forall fun v => (both_le C v).1)

theorem moment_integrable (C : ℝ) : Integrable (fun v => ‖v‖ * weight C v) :=
  (power_six.const_mul |C|).mono' (continuous_norm.mul (weight_continuous C)).aestronglyMeasurable
    (.of_forall fun v => (both_le C v).2)

end Curvature.FIO.CubeKernel
