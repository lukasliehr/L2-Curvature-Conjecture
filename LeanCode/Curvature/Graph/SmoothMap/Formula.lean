import Curvature.Graph.SmoothMap.Rows

/-!
# Quantitative calculus for an affine dependence on second derivatives

The leading coefficient is an operator-valued function on the jet
rectangle. Differentiate its evaluation on the unknown and retain
bounds in operator norm for each term separately.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}

def firstCost (C R : ℝ) (K : ℕ → ℝ) :=
  max 1 (K 0*C + C*(K 1*C)*R + (K 1*C + K 1*C))

def secondCost (C R : ℝ) (K : ℕ → ℝ) :=
  max 1 (C*(K 1*C) + (C ^ 2*(K 2*C)*R + C*(K 1*C)) + (C*(K 2*C) + C*(K 2*C)))

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → E →L[ℝ] F} {B : E → F} {dA : E → E →L[ℝ] E →L[ℝ] F}
    {dB : E → E →L[ℝ] F} {z w : E}

def formula (A : E → E →L[ℝ] F) (B : E → F) (z : E) := A z z + B z

theorem formula_derivative (ha : HasFDerivAt A (dA z) z) (hb : HasFDerivAt B (dB z) z) :
    fderiv ℝ (formula A B) z = A z + (dA z).flip z + dB z :=
  ((ha.clm_apply (hasFDerivAt_id (𝕜 := ℝ) z)).add hb).fderiv

theorem formula_smooth (ha : ContDiffOn ℝ ∞ A U) (hb : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (formula A B) U :=
  (ha.clm_apply contDiffOn_id).add hb

variable {K : ℕ → ℝ}

theorem formula_bound (ha : HasFDerivAt A (dA z) z) (hb : HasFDerivAt B (dB z) z)
    (hz : ‖z‖ ≤ R) (h₀ : ‖A z‖ ≤ K 0*C) (h₁ : ‖dA z‖ ≤ C*(K 1*C))
    (h₂ : ‖dB z‖ ≤ K 1*C + K 1*C) :
    ‖fderiv ℝ (formula A B) z‖ ≤ firstCost C R K := by
  rw [formula_derivative ha hb]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₀ ?_)) h₂).trans (le_max_right _ _))
  exact (dA z).flip.le_of_opNorm_le_of_le
    ((ContinuousLinearMap.opNorm_flip _).trans_le h₁) hz

theorem formula_lipschitz (haz : HasFDerivAt A (dA z) z) (hbz : HasFDerivAt B (dB z) z)
    (haw : HasFDerivAt A (dA w) w) (hbw : HasFDerivAt B (dB w) w)
    (hz : ‖z‖ ≤ R) (h₀ : ‖A z - A w‖ ≤ C*(K 1*C)*‖z-w‖)
    (h₁ : ‖dA w‖ ≤ C*(K 1*C))
    (h₂ : ‖dA z - dA w‖ ≤ C ^ 2*(K 2*C)*‖z-w‖)
    (h₃ : ‖dB z - dB w‖ ≤ (C*(K 2*C) + C*(K 2*C))*‖z-w‖) :
    ‖fderiv ℝ (formula A B) z - fderiv ℝ (formula A B) w‖ ≤ secondCost C R K * ‖z-w‖ := by
  have he : ‖(dA z).flip z - (dA w).flip w‖ ≤
      (C ^ 2*(K 2*C)*R + C*(K 1*C))*‖z-w‖ := by
    have hi : (dA z).flip z - (dA w).flip w =
        (dA z - dA w).flip z + (dA w).flip (z-w) := by
      apply ContinuousLinearMap.ext
      intro h
      simp only [add_apply,ContinuousLinearMap.flip_apply,sub_apply,map_sub]
      abel
    rw [hi,add_mul,mul_right_comm _ R]
    exact (norm_add_le _ _).trans (add_le_add
      ((dA z - dA w).flip.le_of_opNorm_le_of_le
        ((ContinuousLinearMap.opNorm_flip _).trans_le h₂) hz)
      ((dA w).flip.le_of_opNorm_le ((ContinuousLinearMap.opNorm_flip _).trans_le h₁) _))
  rw [formula_derivative haz hbz,formula_derivative haw hbw,add_sub_add_comm,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₀ he)) h₃).trans ?_)
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end

end Curvature.Graph.SmoothMap
