import Curvature.Sobolev.Operators
import Curvature.Weighted.Elliptic.Conjugation.Algebra

/-!
# A uniform perturbation weight

The Hilbert step of `st:fd030-3:inverse`. Choose the shift before
the operators. A two-sided inverse of the perturbed operator is the
Neumann inverse followed on the input side by the original inverse.
-/

open Filter Set
open scoped ENNReal
noncomputable section

namespace Curvature.Weighted.Elliptic
open Conjugation (polynomial difference)

def shiftEpsilon (K W : ℝ) := min (1/4) (2 * (1 + K*W))⁻¹

def shiftIndex (K W : ℝ) := -1/2 + shiftEpsilon K W

variable {K W : ℝ}

theorem shiftEpsilon_mem (hK : 1 ≤ K) (hW : 1 ≤ W) :
    shiftEpsilon K W ∈ Ioc (0:ℝ) (1/4) := by
  have hk := one_pos.trans_le hK
  have hw := one_pos.trans_le hW
  exact ⟨lt_min (by norm_num) (by positivity),min_le_left _ _⟩

theorem shiftIndex_mem (hK : 1 ≤ K) (hW : 1 ≤ W) :
    shiftIndex K W ∈ Ico (-1/2:ℝ) 0 := by
  have he := shiftEpsilon_mem hK hW
  rw [shiftIndex]
  exact ⟨le_add_of_nonneg_right he.1.le,by linarith [he.2]⟩

theorem shift_small (hK : 1 ≤ K) (hW : 1 ≤ W) :
    K * (shiftEpsilon K W * W) < 1/2 := by
  have hk := one_pos.trans_le hK
  have hw := one_pos.trans_le hW
  have he := (shiftEpsilon_mem hK hW).1
  have ht := (le_inv_mul_iff₀ (by positivity : 0 < 2 * (1 + K*W))).mp
    (show shiftEpsilon K W ≤ (2 * (1 + K*W))⁻¹ * 1 by rw [mul_one]; exact min_le_right _ _)
  linarith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem perturbation_bound (L P Q : E →L[ℝ] F) (hK : 1 ≤ K) (hW : 1 ≤ W)
    (hw : ‖P‖ + ‖Q‖ ≤ W) :
    ‖polynomial L P Q (shiftEpsilon K W) - L‖ ≤ shiftEpsilon K W * W := by
  have he := shiftEpsilon_mem hK hW
  have h := difference L P Q (shiftEpsilon K W) 0
  have h₀ : polynomial L P Q 0 = L := by simp [polynomial]
  rw [h₀,sub_zero,abs_zero,add_zero,abs_of_pos he.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((add_le_add le_rfl
    (mul_le_of_le_one_left (norm_nonneg Q) (by linarith [he.2]))).trans hw) he.1.le)

theorem shift_perturbation [CompleteSpace E] (L : E →L[ℝ] F) (R : F →L[ℝ] E)
    (P Q : E →L[ℝ] F) (hl : ∀ x, R (L x) = x) (hr : ∀ y, L (R y) = y)
    (hK : 1 ≤ K) (hW : 1 ≤ W) (hk : ∀ y, ‖R y‖ ≤ K * ‖y‖) (hw : ‖P‖ + ‖Q‖ ≤ W) :
    ∃ B : E ≃L[ℝ] F, (∀ x, B x = polynomial L P Q (shiftEpsilon K W) x) ∧
      ∀ y, ‖B.symm y‖ ≤ 2*K * ‖y‖ := by
  let J := polynomial L P Q (shiftEpsilon K W)
  let T := R.comp (J-L)
  have he : ‖T‖ < 1/2 :=
    ((R.opNorm_comp_le _).trans (mul_le_mul
      (R.opNorm_le_bound (zero_le_one.trans hK) hk) (perturbation_bound L P Q hK hW hw)
      (norm_nonneg _) (zero_le_one.trans hK))).trans_lt (shift_small hK hW)
  obtain ⟨_,_,h₁,h₂,h₃⟩ := Sobolev.neumann T (he.trans (by norm_num))
  let N := Ring.inverse (1+T)
  have hn : ‖N‖ ≤ 2 := h₃.trans (by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖T‖)]
    linarith)
  have ht (x : E) : (1+T) x = R (J x) := by
    change x + R (J x - L x) = _
    rw [map_sub,hl,add_sub_cancel]
  have hi : Function.LeftInverse (N.comp R) J := fun x => by
    change N (R (J x)) = x
    rw [← ht]
    exact DFunLike.congr_fun h₂ x
  have hj : Function.LeftInverse J (N.comp R) := fun y => by
    have hr' : Function.LeftInverse L R := hr
    apply hr'.injective
    rw [← ht]
    exact DFunLike.congr_fun h₁ (R y)
  refine ⟨ContinuousLinearEquiv.equivOfInverse J (N.comp R) hi hj,fun _ => rfl,fun y => ?_⟩
  rw [mul_assoc]
  exact (N.le_of_opNorm_le hn _).trans (mul_le_mul_of_nonneg_left (hk y) (by norm_num))

end Curvature.Weighted.Elliptic
