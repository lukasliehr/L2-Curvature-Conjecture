import Curvature.Parabolic.Interior.Quantitative

/-!
# Collecting the terms at a contact point

The Hessian terms cancel after localization. The terms of degree
two and three use only ψH. No negative powers of the cutoff enter
the estimate, and the same numerical bound covers both flags.
-/

open Set
noncomputable section

namespace Curvature.Parabolic.Interior

set_option maxHeartbeats 450000

theorem collect {K B η σ H X q M p a b c d : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hσ : 0 ≤ σ) (hp : p ∈ Icc (0:ℝ) 1) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hq : η^2 ≤ q) (he : p^4*H^2 = M*q)
    (ha : H^2/2 - lowerCost K*η^2 ≤ a)
    (hb : b ≤ upperCost K * (η^2+H^2+σ*H^4) - X^2/2)
    (hc : c ≤ 4*p^3 * (driftCost K B * (1+H)))
    (hd : |d| ≤ 128*B*p^3*H*X)
    (ht : 0 ≤ p^4*b + c*H^2 - d - M*a) :
    M*H^2/2 ≤ totalCost K B * (η^2 + (p*H)^2 + (p*H)^3 + σ*(p*H)^4) := by
  let S := η^2 + (p*H)^2 + (p*H)^3 + σ*(p*H)^4
  have hk := zero_le_one.trans hK
  have hp₀ := hp.1
  have hp₁ := hp.2
  have hm : M*η^2 ≤ S := by
    refine (mul_le_mul_of_nonneg_left hq hM).trans (he.symm.trans_le ?_)
    have hv := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp₀ hp₁
      (by decide : 2 ≤ 4)) (sq_nonneg H)
    unfold S
    nlinarith only [hv,sq_nonneg η,show 0 ≤ (p*H)^3 by positivity,
      mul_nonneg hσ (show 0 ≤ (p*H)^4 by positivity)]
  have hs : p^4 * (η^2 + H^2 + σ*H^4) ≤ S := by
    have hu := mul_le_of_le_one_left (sq_nonneg η) (pow_le_one₀ (n := 4) hp₀ hp₁)
    have hv := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp₀ hp₁
      (by decide : 2 ≤ 4)) (sq_nonneg H)
    unfold S
    nlinarith only [hu,hv,show 0 ≤ (p*H)^3 by positivity]
  have hs' : p^3 * (1+H) * H^2 ≤ S := by
    have hv := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp₀ hp₁
      (by decide : 2 ≤ 3)) (sq_nonneg H)
    unfold S
    nlinarith only [hv,sq_nonneg η,mul_nonneg hσ (show 0 ≤ (p*H)^4 by positivity)]
  have hs'' : p^2 * H^2 ≤ S := by
    unfold S
    nlinarith only [sq_nonneg η,show 0 ≤ (p*H)^3 by positivity,
      mul_nonneg hσ (show 0 ≤ (p*H)^4 by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hm
    (by unfold lowerCost; positivity : 0 ≤ lowerCost K)
  have h₂ := mul_le_mul_of_nonneg_left hs
    (by unfold upperCost; positivity : 0 ≤ upperCost K)
  have h₃ := mul_le_mul_of_nonneg_left hs'
    (by unfold driftCost; positivity : 0 ≤ 4 * driftCost K B)
  have h₄ := mul_le_mul_of_nonneg_left hs'' (sq_nonneg (128*B))
  change M*H^2/2 ≤ totalCost K B * S
  unfold totalCost
  linarith only [h₁,h₂,h₃,h₄,ht,mul_le_mul_of_nonneg_left ha hM,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ p^4 by positivity),
    mul_le_mul_of_nonneg_right hc (sq_nonneg H),
    neg_le_abs d,hd,absorb_cross p H X B]

end Curvature.Parabolic.Interior
