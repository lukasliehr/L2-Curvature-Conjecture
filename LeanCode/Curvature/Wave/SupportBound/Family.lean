import Curvature.Wave.SupportBound.Constants
import Curvature.Wave.EnergyFamily.Basic

/-!
# The finite square sum of the differentiated source

For `st:a3-linear-wave:support-independent`, the contribution of
each commutator is weighted by two to its differential order. The
square sum of those weights is exactly the square of Lₛ.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Wave.SupportBound
open Sobolev

variable {E : Type*} [NormedAddCommGroup E] {d s : ℕ} {lam M U F V : ℝ}
    {f R G : MultiIndex d → E}

theorem remainder_bound {C : ℝ} (hc : 0 ≤ C)
    (hR : ∀ α ∈ indices d s, ‖R α‖ ≤ 2 ^ (∑ j, α j) * C) :
    familyNorm (indices d s) R ≤ Multipliers.L d s * C := by
  apply le_of_sq_le_sq _ (mul_nonneg (show 0 ≤ Multipliers.L d s from Real.sqrt_nonneg _) hc)
  rw [familyNorm_sq,mul_pow,Multipliers.L_sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun α hα => (pow_le_pow_left₀ (norm_nonneg _) (hR α hα) 2).trans_eq ?_
  rw [mul_pow,← pow_mul,mul_comm (∑ j, α j) 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num]

theorem family_bound (hl : 0 < lam) (hM : 0 ≤ M) (hU : 0 ≤ U) (hF : 0 ≤ F)
    (hV : V ≤ D d s lam M * (F + U))
    (hf : familyNorm (indices d s) f ≤ F)
    (hR : ∀ α ∈ indices d s, ‖R α‖ ≤
      2 ^ (∑ j, α j) * M * (V + ((d : ℝ)+1) * U))
    (hG : ∀ α ∈ indices d s, G α = f α + R α) :
    familyNorm (indices d s) G ≤ a d s lam M * F + b d s lam M * U := by
  have he : familyNorm (indices d s) G = familyNorm (indices d s) (fun α => f α + R α) := by
    unfold familyNorm
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun α hα => by rw [hG α hα])
  let C := M * (D d s lam M * (F + U) + ((d : ℝ)+1) * U)
  have hc : 0 ≤ C := by
    have := D_nonneg d s hl hM
    unfold C
    positivity
  have hr : familyNorm (indices d s) R ≤ Multipliers.L d s * C := by
    apply remainder_bound hc
    intro α hα
    refine (hR α hα).trans ?_
    unfold C
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hV _) (by positivity)
  rw [he]
  refine (familyNorm_add_le _ _ _).trans ((add_le_add hf hr).trans_eq ?_)
  unfold a b C
  ring

end Curvature.Wave.SupportBound
