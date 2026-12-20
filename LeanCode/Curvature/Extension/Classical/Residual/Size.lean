import Curvature.Extension.Classical.Residual.Linear
import Curvature.Extension.Classical.Free.Metric
import Curvature.Extension.Classical.Products.Scalar

/-!
# Uniform smallness in the metric slot

The Fourier estimate for the weighted Cartesian norm transfers to the
ordered Hilbert norm through the graph comparison. Neither the bound
nor the chosen radius depends on an input field.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Weighted

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def supConstant : ℝ := 1 + 2 ^ (1 / 4 : ℝ) *
  ((pointConstant (-1/2)).toReal * backConstant 2 (-1/2))

theorem supConstant_ge_one : 1 ≤ supConstant := by
  unfold supConstant
  exact le_add_of_nonneg_right (by positivity)

theorem supConstant_pos : 0 < supConstant := zero_lt_one.trans_le supConstant_ge_one

variable [FiniteDimensional ℝ E]

theorem A_bound (u : A E) (x : X) :
    p x ^ (1 / 2 : ℝ) * ‖u.representative x‖ ≤ supConstant * ‖u‖ := by
  have he := on_top u.representative_ae
  have hm := mem_iff.mp u.mem
  have h := (hm.congr he.symm).pointwise_bound u.continuous_representative x
  rw [← hm.1.norm_congr he.symm] at h
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (pointConstant_lt_top _).ne hm.2.ne) h
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), powWeight, norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos x) _).le, ENNReal.toReal_mul,
    show -(-1 / 2:ℝ) = 1 / 2 by norm_num] at hb
  have h₁ := (powers_comparison x (1/2)).2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num] at h₁
  apply (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left u.original_bound
    (ENNReal.toReal_nonneg (a := pointConstant (-1/2)))
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
  rw [supConstant, add_mul, one_mul, mul_assoc, mul_assoc]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem A_sup (u : A E) (x : X) : ‖u.representative x‖ ≤ supConstant * ‖u‖ :=
  (le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x))
      (by norm_num : (0:ℝ) ≤ 1 / 2))).trans (A_bound u x)

end

def inputSeed : Input →L[ℝ] P := WithLp.sndL 1 ℝ Correction P

def inputCorrection : Input →L[ℝ] Correction := WithLp.fstL 1 ℝ Correction P

def total : Input →L[ℝ] P := inputSeed + correctionSpace.subtypeL.comp inputCorrection

def h : Input →L[ℝ] A Sym :=
  (WithLp.fstL 2 ℝ (A Sym) (T Sym)).comp total

def W : Input →L[ℝ] T Sym :=
  (WithLp.sndL 2 ℝ (A Sym) (T Sym)).comp total

theorem h_apply (y : Input) : h y = y.snd.fst + y.fst.val.fst := rfl
theorem W_apply (y : Input) : W y = y.snd.snd + y.fst.val.snd := rfl

theorem norm_total (y : Input) : ‖total y‖ ≤ ‖y‖ := by
  exact (norm_add_le y.snd y.fst.val).trans_eq ((add_comm _ _).trans (input_norm y).symm)

theorem norm_h (y : Input) : ‖h y‖ ≤ ‖y‖ :=
  (WithLp.norm_fst_le _ (total y)).trans (norm_total y)

theorem norm_W (y : Input) : ‖W y‖ ≤ ‖y‖ :=
  (WithLp.norm_snd_le _ (total y)).trans (norm_total y)

theorem metricField_eq (y : Input) (x : X) :
    metricField y.fst y.snd x = eSym + (h y).representative x := by
  rw [metricField, h_apply, A.representative_add, Pi.add_apply, add_assoc]

theorem metric_elliptic {τ : ℝ} (hτ : supConstant * τ ≤ 1 / 2)
    {y : Input} (hy : y ∈ ball (0 : Input) τ) : Elliptic (metricField y.fst y.snd) := by
  rw [show metricField y.fst y.snd = _ from funext (metricField_eq y)]
  refine elliptic_of_small fun x => (A_sup (h y) x).trans ?_
  rw [mem_ball, dist_zero_right] at hy
  exact (mul_le_mul_of_nonneg_left ((norm_h y).trans hy.le) supConstant_pos.le).trans hτ

end Curvature.Extension.Classical.Residual
