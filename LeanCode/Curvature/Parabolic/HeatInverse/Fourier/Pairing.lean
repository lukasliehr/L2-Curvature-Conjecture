import Curvature.Parabolic.HeatInverse.Fourier.Strong

/-!
# Pairing formulas for the negative Laplacian

At any real order s, the trace norm squared pairs order s with the
shifted operator. The norm of the shifted operator is exactly the
order s+2 norm. All identities are tested before taking the real
part, so they also determine the complex operator.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Parabolic.HeatInverse
open Sobolev (Domain Hs weight weight_pos Complexified)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {s : ℝ}

namespace Spectral

theorem pairing (x y : Hs s d E) :
    RCLike.re ⟪x,y⟫_ℂ =
      ∫ ξ, weight ξ ^ (2*s) * (⟪x.frequency ξ,y.frequency ξ⟫_ℂ).re := by
  change RCLike.re (Sobolev.pairing ℂ y x) = _
  rw [Hs.pairing_eq_integral,← integral_re (Hs.integrable_weighted_pair y x)]
  simp only [Sobolev.pairing,RCLike.smul_re]
  rfl

theorem band_frequency (n : ℕ) (y : Hs s d E) :
    ((-laplace s d E) (lift s d E n y)).frequency =ᵐ[volume] fun ξ =>
      if lambda ξ ≤ n then (-slow ξ) • y.frequency ξ else 0 := by
  rw [neg_apply,← neg_one_smul ℂ]
  refine (Hs.frequency_smul _ _).trans ?_
  filter_upwards [laplace_frequency s (lift s d E n y),lift_frequency n y] with ξ hξ hξ'
  rw [Pi.smul_apply,hξ,hξ',low]
  split <;> simp

theorem selfAdjoint (n : ℕ) (x y : Hs s d E) :
    ⟪x,(-laplace s d E) (lift s d E n y)⟫_ℂ =
      ⟪(-laplace s d E) (lift s d E n x),y⟫_ℂ := by
  change Sobolev.pairing ℂ _ x = Sobolev.pairing ℂ y _
  rw [Hs.pairing_eq_integral,Hs.pairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [band_frequency n x,band_frequency n y] with ξ hx hy
  rw [hx,hy,Sobolev.pairing,Sobolev.pairing]
  split
  · apply congrArg (fun z : ℂ => weight ξ ^ (2*s) • z)
    rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal]
  · simp

theorem symmetric (n : ℕ) (x y : Hs s d E) :
    RCLike.re ⟪x,(-laplace s d E) (lift s d E n y)⟫_ℂ =
      RCLike.re ⟪y,(-laplace s d E) (lift s d E n x)⟫_ℂ := by
  rw [selfAdjoint,inner_re_symm]

private theorem inner_eq_norm (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 :=
  (@norm_sq_eq_re_inner ℂ _ _ _ _ x).symm

theorem nonnegative (n : ℕ) (x : Hs s d E) :
    0 ≤ RCLike.re ⟪x,(-laplace s d E) (lift s d E n x)⟫_ℂ := by
  rw [pairing]
  refine integral_nonneg_of_ae ?_
  filter_upwards [band_frequency n x] with ξ hx
  rw [Pi.zero_apply,hx]
  split
  · rw [← Complex.coe_smul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,inner_eq_norm]
    have := weight_pos ξ
    unfold slow
    rw [neg_neg]
    positivity
  · simp

theorem shifted_pair (z : Hs (s+2) d E) :
    ‖Hs.lower (by linarith : s+1 ≤ s+2) z‖^2 =
      RCLike.re ⟪Hs.lower (by linarith : s ≤ s+2) z,shifted s d E z⟫_ℂ := by
  rw [pairing,Hs.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Hs.frequency_lower (by linarith : s+1 ≤ s+2) z,
    Hs.frequency_lower (by linarith : s ≤ s+2) z,shifted_frequency s z] with ξ hx hy hz
  rw [hx,hy,hz,← Complex.coe_smul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,inner_eq_norm,lambda_eq,← mul_assoc,← Real.rpow_two (weight ξ),
    ← Real.rpow_add (weight_pos ξ),show 2*(s+1) = 2*s+2 by ring]

theorem band_bounds (n : ℕ) (x : Hs s d E) :
    ‖(-laplace s d E) (lift s d E n x)‖ ≤ (n:ℝ) * ‖x‖ ∧
    ‖Hs.lower (by linarith : s+1 ≤ s+2) (lift s d E n x)‖ ≤ Real.sqrt n * ‖x‖ := by
  constructor
  · rw [neg_apply,norm_neg]
    exact (laplace_norm_le s _).trans (lift_bound n x)
  apply le_of_sq_le_sq _ (by positivity)
  have he := inclusion n x
  rw [Hs.lower_trans] at he
  rw [shifted_pair,he,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (re_inner_le_norm _ _).trans ?_
  rw [shifted_norm]
  exact (mul_le_mul (contract n x) (lift_bound n x) (norm_nonneg _) (norm_nonneg _)).trans_eq
    (by ring)

theorem first (z : Hs (s+2) d E) :
    ‖Hs.lower (by linarith : s+1 ≤ s+2) z‖^2 =
      ‖Hs.lower (by linarith : s ≤ s+2) z‖^2 +
      RCLike.re ⟪Hs.lower (by linarith : s ≤ s+2) z,(-laplace s d E) z⟫_ℂ := by
  have he : Hs.lower (by linarith : s ≤ s+2) z + (-laplace s d E) z = shifted s d E z := by
    rw [neg_apply,← sub_eq_add_neg,← shifted_add,add_sub_cancel_right]
  rw [shifted_pair,← he,inner_add_right,map_add,← norm_sq_eq_re_inner]

theorem second (z : Hs (s+2) d E) :
    ‖z‖ = ‖Hs.lower (by linarith : s ≤ s+2) z + (-laplace s d E) z‖ := by
  rw [neg_apply,← sub_eq_add_neg,← shifted_add,add_sub_cancel_right,shifted_norm]

end Spectral
end Curvature.Parabolic.HeatInverse
