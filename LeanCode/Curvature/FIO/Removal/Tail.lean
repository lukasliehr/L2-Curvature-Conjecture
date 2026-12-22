import Curvature.FIO.CubeKernel.Weight
import Curvature.Sobolev.IntegerOrder
import Mathlib.Data.PNat.Basic

/-!
# Compact-test tails in frequency

In `sc:fio:actual-inverse`, the compact-test majorant vanishes
on the entire low-frequency ball. Its square is bounded by the
integrable Gram weight, uniformly in the positive integer cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.FIO.Removal
open CubeKernel (weight weight_eq weight_integrable)

def decay (n : ℕ+) (ξ : X) := if ‖ξ‖ ≤ (n:ℝ) then (0:ℝ) else ((1+‖ξ‖)^7)⁻¹

def tail (n : ℕ+) := √(∫ ξ, decay n ξ ^ 2)

theorem decay_measurable (n : ℕ+) : Measurable (decay n) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const
    ((measurable_const.add measurable_norm).pow_const (7:ℕ)).inv

theorem decay_nonneg (n : ℕ+) (ξ : X) : 0 ≤ decay n ξ := by
  unfold decay
  split_ifs <;> positivity

theorem tail_nonneg (n : ℕ+) : 0 ≤ tail n := Real.sqrt_nonneg _

theorem decay_square (n : ℕ+) (ξ : X) : ‖decay n ξ ^ 2‖ ≤ weight 1 ξ := by
  rw [Real.norm_of_nonneg (sq_nonneg _),decay,weight_eq,one_mul]
  split_ifs
  · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  rw [sq]
  exact mul_le_of_le_one_left (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))

theorem decay_mem (n : ℕ+) : MemLp (decay n) 2 volume :=
  (memLp_two_iff_integrable_sq (decay_measurable n).aestronglyMeasurable).mpr
    ((weight_integrable 1).mono' ((decay_measurable n).pow_const (2:ℕ)).aestronglyMeasurable
      (.of_forall (decay_square n)))

theorem tail_zero : Tendsto tail atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ+ => (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have h : Tendsto (fun n : ℕ+ => ∫ ξ, decay n ξ ^ 2) atTop (𝓝 (∫ _ : X, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (weight 1)
      (.of_forall fun n => ((decay_measurable n).pow_const (2:ℕ)).aestronglyMeasurable)
      (.of_forall fun n => .of_forall (decay_square n)) (weight_integrable 1)
      (.of_forall fun ξ => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he.eventually (eventually_ge_atTop ‖ξ‖)] with n hn
    simp [decay,show ‖ξ‖ ≤ (n:ℝ) from hn]
  unfold tail
  simpa only [integral_zero,Real.sqrt_zero] using h.sqrt

theorem holder (n : ℕ+) (f : Scalar) :
    Integrable (fun ξ => decay n ξ * ‖f ξ‖) ∧
      (∫ ξ, decay n ξ * ‖f ξ‖) ≤ tail n * ‖f‖ := by
  refine ⟨(decay_mem n).integrable_mul (Lp.memLp f).norm,?_⟩
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume)
    (f := decay n) (g := fun ξ => ‖f ξ‖) Real.HolderConjugate.two_two
    (.of_forall (decay_nonneg n)) (.of_forall fun _ => norm_nonneg _)
    (by simpa using decay_mem n) (by simpa using (Lp.memLp f).norm)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,← Sobolev.l2_norm_sq f,
    Real.sqrt_sq (norm_nonneg _),tail] using hb

end Curvature.FIO.Removal
