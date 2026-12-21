import Curvature.Restart.WeightedData.Continuity.Tail
import Curvature.Restart.WeightedExterior.Pointwise
import Curvature.Weighted.ExteriorCutoff.Bounds
import Curvature.Extension.Ball.Density.Pointwise
import Curvature.Weighted.Products.Gradient

/-!
# A uniform compact annular multiplier

Step 1 of `st:fd204-2:weighted-data`. The two transition regions
cost the same differentiated cutoff constant. Both scale parameters
can be chosen independently of the metric and of time.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

open Sobolev (classicalGradient axis)
open Weighted (weight_pos weight_smooth)
open Weighted.FilledMetric (θR χR_smooth χ_range)
open Extension.Ball.Density (D₁ D₁_smul_bound)

def cutoffCost := Weighted.ExteriorCutoff.uniform.choose
def gradientCost := 1 + 2 * cutoffCost

theorem cutoffCost_pos : 0 < cutoffCost := Weighted.ExteriorCutoff.uniform.choose_spec.1

def mask (L P : ℝ) : X → ℝ := χR L • θR P
def multiplier (L P : ℝ) : X → ℝ := weight • mask L P

variable {L P R : ℝ} {x : X}

theorem mask_apply (L P : ℝ) (x : X) : mask L P x = χR L x * (1-χR P x) := rfl
theorem multiplier_apply (L P : ℝ) (x : X) :
    multiplier L P x = weight x * mask L P x := rfl

theorem ζ_eq (L P : ℝ) (x : X) : ζ (multiplier L P) x = mask L P x := by
  rw [ζ,multiplier_apply,mul_div_cancel_left₀ _ (weight_pos _).ne']

theorem inner_range (L : ℝ) (x : X) : χR L x ∈ Icc (0:ℝ) 1 := χ_range _
theorem outer_range (P : ℝ) (x : X) : θR P x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (inner_range P x).2,sub_le_self _ (inner_range P x).1⟩

theorem mask_range (L P : ℝ) (x : X) : mask L P x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (inner_range L x).1 (outer_range P x).1,
    mul_le_one₀ (inner_range L x).2 (outer_range P x).1 (outer_range P x).2⟩

theorem outer_smooth (P : ℝ) : ContDiff ℝ ∞ (θR P) := contDiff_const.sub (χR_smooth _)

theorem mask_smooth (L P : ℝ) : ContDiff ℝ ∞ (mask L P) :=
  (χR_smooth L).smul (outer_smooth P)

theorem mask_one (hL : 0 < L) (hP : 0 < P) (h : 2*L ≤ ‖x‖) (h' : ‖x‖ ≤ P) :
    mask L P x = 1 := by
  rw [mask_apply,Weighted.ExteriorCutoff.outer hL h,Weighted.ExteriorCutoff.inner hP h',
    sub_zero,one_mul]

theorem mask_zero (hL : 0 < L) (P : ℝ) (h : ‖x‖ ≤ L) : mask L P x = 0 := by
  rw [mask_apply,Weighted.ExteriorCutoff.inner hL h,zero_mul]

theorem multiplier_le (L P : ℝ) (x : X) : multiplier L P x ≤ weight x :=
  mul_le_of_le_one_right (weight_pos _).le (mask_range L P x).2

theorem support (hL : 0 < L) (hP : 0 < P) :
    tsupport (multiplier L P) ⊆ shell L (2*P) := by
  apply closure_minimal _ (shell_compact _ _).isClosed
  intro x hx
  constructor
  · exact le_of_not_gt fun h => hx (by
      rw [multiplier_apply,mask_zero hL P h.le,mul_zero])
  · exact le_of_not_gt fun h => hx (by
      rw [multiplier_apply,mask_apply,Weighted.ExteriorCutoff.outer hP h.le,
        sub_self,mul_zero,mul_zero])

theorem weight_gradient (x : X) : ‖D₁ weight x‖ ≤ 1 := by
  have he : D₁ weight x = (weight x)⁻¹ • x := by
    ext1 i
    change fderiv ℝ weight x (axis i) = _
    rw [Weighted.weight_derivative]
    simp [axis,EuclideanSpace.inner_single_right,div_eq_mul_inv,mul_comm]
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos x).le),
    inv_mul_le_iff₀ (weight_pos x),mul_one]
  exact Weighted.norm_le_weight x

theorem mask_gradient (hL : 1 ≤ L) (hP : 1 ≤ P) (x : X) :
    weight x * ‖D₁ (mask L P) x‖ ≤ 2 * cutoffCost := by
  have h (r : ℝ) (hr : 1 ≤ r) := Weighted.ExteriorCutoff.uniform.choose_spec.2 r hr x
  have hl : weight x * ‖D₁ (χR L) x‖ ≤ cutoffCost := (h L hL).2.1
  have hp : weight x * ‖D₁ (θR P) x‖ ≤ cutoffCost :=
    (h P hP).1.symm.trans_le (h P hP).2.1
  have h₁ := D₁_smul_bound (x := x) (χR_smooth L).contDiffAt (outer_smooth P).contDiffAt
  rw [Real.norm_of_nonneg (inner_range L x).1,Real.norm_of_nonneg (outer_range P x).1] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (weight_pos _).le).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (inner_range L x).2) (weight_pos _).le).trans hp)
    ((mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (norm_nonneg _) (outer_range P x).2) (weight_pos _).le).trans hl)

theorem admissible (hR : 1 ≤ R) (hL : R+1 ≤ L) (hP : 2*L < P) :
    Multiplier R gradientCost (multiplier L P) := by
  have hs := support (by linarith : 0 < L) (by linarith : 0 < P)
  refine ⟨(weight_smooth.smul (mask_smooth L P)).contDiffOn,
    fun x _ => mul_nonneg (weight_pos _).le (mask_range L P x).1,
    (shell_compact _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    fun x hx => (by linarith : R < L).trans_le (hs hx).1,fun x _ => ?_⟩
  rw [D_one]
  have h := D₁_smul_bound (x := x) weight_smooth.contDiffAt (mask_smooth L P).contDiffAt
  rw [Real.norm_of_nonneg (weight_pos _).le,Real.norm_of_nonneg (mask_range L P x).1] at h
  rw [gradientCost,add_comm]
  exact h.trans (add_le_add (mask_gradient (by linarith : 1 ≤ L) (by linarith : 1 ≤ P) x)
    (mul_le_one₀ (weight_gradient x) (mask_range L P x).1 (mask_range L P x).2))

end Curvature.Restart.Exterior.Continuity
