import Curvature.Analysis.Lorentz.Sobolev.Band

/-!
# Summing the disjoint differential bands

For st:x3-011:euclidean-lorentz-sobolev the estimate for a single
truncation uses only the supplied real scalar Sobolev inequality.
The factor 6 is the square root of the product of the upper dyadic
factor 9 and the index translation factor 4.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Lorentz
open Sobolev (Domain Gradient classicalGradient axis S₃)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Domain 3 → E} {a : ℝ} {x : Domain 3} {φ : ℝ → ℝ}

variable {S : ℝ} {k : ℕ∞ω}

namespace Profile
variable (H : Profile φ)

include H

theorem dyadic_sum (hk : k ≤ (∞ : ℕ∞ω)) (h₁ : 1 ≤ k)
    (hs : ∀ w : Domain 3 → ℝ, ContDiff ℝ k w → HasCompactSupport w →
      eLpNorm w 6 volume ≤ ENNReal.ofReal S * eLpNorm (classicalGradient w) 2 volume)
    (hv : ContDiff ℝ k v) (hc : HasCompactSupport v) :
    (∑' j : ℤ, ENNReal.ofReal ((2:ℝ)^j)^2 *
        distribution volume v ((2:ℝ)^(j+1)) ^ (1/3:ℝ)) ≤
      ENNReal.ofReal S ^ 2 * (ENNReal.ofReal (slope φ) ^ 2 *
        eLpNorm (classicalGradient v) 2 volume ^ 2) := by
  let F := fun x => ‖classicalGradient v x‖ₑ ^ 2
  have he : eLpNorm (classicalGradient v) 2 volume ^ 2 = ∫⁻ x, F x := by
    simpa [F] using eLpNorm_nnreal_pow_eq_lintegral (f := classicalGradient v)
      (μ := volume) (p := 2) two_ne_zero
  have hh (j : ℤ) : ENNReal.ofReal ((2:ℝ)^j)^2 *
      distribution volume v ((2:ℝ)^(j+1)) ^ (1/3:ℝ) ≤
      ENNReal.ofReal S ^ 2 * (ENNReal.ofReal (slope φ) ^ 2 * ∫⁻ x in ringSet v j, F x) := by
    have ha : 0 < (2:ℝ)^j := by positivity
    have h := H.level_bound ha hv.continuous
    have hu := hs _ (H.regular hk ha hv) (H.truncate_compact _ hc)
    have hsq := pow_le_pow_left' hu 2
    rw [mul_pow] at hsq
    rw [show (2:ℝ)^(j+1) = 2*2^j by rw [zpow_add₀ (by norm_num),zpow_one,mul_comm]]
    exact (h.trans hsq).trans (mul_le_mul_right (H.gradient_energy (hv.of_le h₁) j) _)
  refine (ENNReal.tsum_le_tsum hh).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,← lintegral_iUnion
    (ring_measurable hv.continuous) (ring_disjoint v),he]
  exact mul_le_mul_right (mul_le_mul_right (setLIntegral_le_lintegral _ _) _) _

theorem sobolev (hk : k ≤ (∞ : ℕ∞ω)) (h₁ : 1 ≤ k) (hS : 0 < S)
    (hs : ∀ w : Domain 3 → ℝ, ContDiff ℝ k w → HasCompactSupport w →
      eLpNorm w 6 volume ≤ ENNReal.ofReal S * eLpNorm (classicalGradient w) 2 volume)
    (hv : ContDiff ℝ k v) (hc : HasCompactSupport v) :
    two volume v 6 ≤ ENNReal.ofReal (6*slope φ*S) * eLpNorm (classicalGradient v) 2 volume := by
  have hh := (dyadic_bounds volume v (by norm_num : (0:ℝ) < 6)).2
  rw [dyadic_shift,show (2/6:ℝ) = 1/3 by norm_num] at hh
  have h := H.dyadic_sum hk h₁ hs hv hc
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2),ENNReal.rpow_two,ENNReal.rpow_two]
  refine (hh.trans (mul_le_mul_right (mul_le_mul_right h _) _)).trans_eq ?_
  rw [mul_comm (6*slope φ) S,ENNReal.ofReal_mul hS.le,ENNReal.ofReal_mul (by norm_num)]
  norm_num
  ring

end Profile

theorem smooth_sobolev (H : Profile φ) (hS : 0 < S)
    (hs : ∀ w : Domain 3 → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm w 6 volume ≤ ENNReal.ofReal S * eLpNorm (classicalGradient w) 2 volume)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    two volume v 6 ≤ ENNReal.ofReal (6*slope φ*S) * eLpNorm (classicalGradient v) 2 volume :=
  H.sobolev le_rfl (by simp) hS hs hv hc

theorem compact_two (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    two volume v 6 ≤ ENNReal.ofReal (6*Cθ*S₃) * eLpNorm (classicalGradient v) 2 volume :=
  standard_profile.sobolev (by simp) le_rfl Sobolev.S₃_pos
    (fun _ hw hk => Sobolev.sobolev_three_smooth hw hk) hv hc

theorem combined {x y z : ℝ≥0∞}
    (h₁ : x ≤ ENNReal.ofReal S₃ * z) (h₂ : y ≤ ENNReal.ofReal (6*Cθ*S₃) * z) :
    x + y ≤ ENNReal.ofReal (S₃ * (1 + 6*Cθ)) * z := by
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← add_mul,← ENNReal.ofReal_add Sobolev.S₃_pos.le
    (mul_nonneg (mul_nonneg (by norm_num) Cθ_nonneg) Sobolev.S₃_pos.le)]
  congr 2
  ring

theorem compact_sobolev (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    eLpNorm v 6 volume + two volume v 6 ≤
      ENNReal.ofReal (S₃ * (1 + 6*Cθ)) * eLpNorm (classicalGradient v) 2 volume :=
  combined (Sobolev.sobolev_three_smooth hv hc) (compact_two hv hc)

section Complex
attribute [local instance] InnerProductSpace.complexToReal

theorem smooth_sobolev_complex {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {u : Domain 3 → F} (H : Profile φ) (hS : 0 < S)
    (hs : ∀ w : Domain 3 → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm w 6 volume ≤ ENNReal.ofReal S * eLpNorm (classicalGradient w) 2 volume)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    two volume u 6 ≤ ENNReal.ofReal (6*slope φ*S) * eLpNorm (classicalGradient u) 2 volume :=
  smooth_sobolev H hS hs hu hc

end Complex
end Curvature.Lorentz
