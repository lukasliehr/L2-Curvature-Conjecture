import Curvature.Analysis.Lorentz.Sobolev.Profile

/-!
# Gradient of a dyadic truncation

For st:x3-011:euclidean-lorentz-sobolev the estimate for the
differential uses the ordered Hilbert tuple of the three coordinate
directions. The norm on the target is 1-Lipschitz, including for
the zero-dimensional target. No target dimension enters the bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Lorentz
open Sobolev (Domain Gradient classicalGradient axis S₃)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Domain 3 → E} {a : ℝ} {x : Domain 3} {φ : ℝ → ℝ}

namespace Profile
variable (H : Profile φ)

include H

theorem derivative_zero (ha : 0 < a) (hv : ContDiff ℝ 1 v) (hx : ‖v x‖ ∉ Ioo a (2*a)) :
    fderiv ℝ (truncate φ a v) x = 0 := by
  by_cases hz : v x = 0
  · rw [(H.locally_zero ha hv.continuous hz).fderiv_eq,fderiv_const_apply]
  have hh : a⁻¹ * ‖v x‖ ∉ Ioo (1:ℝ) 2 := by
    rintro ⟨hl,hu⟩
    refine hx ⟨?_,?_⟩
    · simpa only [mul_one] using (lt_inv_mul_iff₀ ha).mp hl
    · rwa [mul_comm,← inv_mul_lt_iff₀ ha]
  rw [H.derivative ha hv hz,H.deriv_zero hh,zero_smul]

theorem directional_bound (ha : 0 < a) (hv : ContDiff ℝ 1 v) (x u : Domain 3) :
    ‖fderiv ℝ (truncate φ a v) x u‖ ≤ slope φ * ‖fderiv ℝ v x u‖ := by
  by_cases hz : v x = 0
  · rw [(H.locally_zero ha hv.continuous hz).fderiv_eq,fderiv_const_apply,zero_apply,norm_zero]
    exact mul_nonneg H.nonneg (norm_nonneg _)
  rw [H.derivative ha hv hz,smul_apply,ContinuousLinearMap.comp_apply,norm_smul,Real.norm_eq_abs]
  let L := fderiv ℝ (fun w : E => ‖w‖) (v x)
  have hn : ‖L‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ
      (f := fun w : E => ‖w‖) (x₀ := v x) lipschitzWith_one_norm
  exact mul_le_mul (H.deriv_bound _) ((L.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hn)) (norm_nonneg _) H.nonneg

theorem gradient_bound (ha : 0 < a) (hv : ContDiff ℝ 1 v) (x : Domain 3) :
    ‖classicalGradient (truncate φ a v) x‖ ≤ slope φ * ‖classicalGradient v x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg H.nonneg (norm_nonneg _))
  rw [mul_pow,Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (H.directional_bound ha hv x (axis i)) 2).trans_eq
      (mul_pow _ _ 2)

theorem gradient_zero (ha : 0 < a) (hv : ContDiff ℝ 1 v) (hx : ‖v x‖ ∉ Ioo a (2*a)) :
    classicalGradient (truncate φ a v) x = 0 := by
  ext i
  exact DFunLike.congr_fun (H.derivative_zero ha hv hx) (axis i)

omit [InnerProductSpace ℝ E] in
theorem level_bound (ha : 0 < a) (hv : Continuous v) :
    ENNReal.ofReal a ^ 2 * distribution volume v (2*a) ^ (1/3:ℝ) ≤
      eLpNorm (truncate φ a v) 6 volume ^ 2 := by
  let V := {x | 2*a < ‖v x‖}
  have hm : MeasurableSet V := measurableSet_lt measurable_const hv.norm.measurable
  have he : eLpNorm (V.indicator (fun _ => a)) 6 volume ≤
      eLpNorm (truncate φ a v) 6 volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx,H.truncate_high ha (le_of_lt (show 2*a < ‖v x‖ from hx))]
    · rw [indicator_of_notMem hx,norm_zero]
      exact norm_nonneg _
  have hh : eLpNorm (V.indicator (fun _ => a)) 6 volume ^ 2 =
      ENNReal.ofReal a ^ 2 * distribution volume v (2*a) ^ (1/3:ℝ) := by
    rw [eLpNorm_indicator_const hm (by norm_num) (by simp),Real.enorm_of_nonneg ha.le,
      mul_pow,← ENNReal.rpow_mul_natCast,ENNReal.toReal_ofNat,
      show (1/6:ℝ) * (↑(2:ℕ) : ℝ) = 1/3 by norm_num]
    rfl
  exact hh.symm.trans_le (pow_le_pow_left' he 2)

def ringSet (v : Domain 3 → E) (j : ℤ) := (fun x => ‖v x‖) ⁻¹' band j

omit H [InnerProductSpace ℝ E] in
theorem ring_measurable (hv : Continuous v) (j : ℤ) : MeasurableSet (ringSet v j) :=
  measurableSet_Ico.preimage hv.norm.measurable

omit H [InnerProductSpace ℝ E] in
theorem ring_disjoint (v : Domain 3 → E) :
    Pairwise (Function.onFun Disjoint (ringSet v)) :=
  fun _ _ hij => (band_disjoint hij).preimage _

theorem gradient_energy (hv : ContDiff ℝ 1 v) (j : ℤ) :
    eLpNorm (classicalGradient (truncate φ (2^j) v)) 2 volume ^ 2 ≤
      ENNReal.ofReal (slope φ)^2 * ∫⁻ x in ringSet v j, ‖classicalGradient v x‖ₑ ^ 2 := by
  have hz : (2:ℝ)^(j+1) = 2*2^j := by rw [zpow_add₀ (by norm_num),zpow_one,mul_comm]
  have he (f : Domain 3 → Gradient 3 ℝ) :
      eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume) (p := 2) two_ne_zero
  rw [he,← lintegral_const_mul' _ _ (by finiteness),← lintegral_indicator
    (ring_measurable hv.continuous j)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ ringSet v j
  · rw [indicator_of_mem hx,← mul_pow]
    have h := ENNReal.ofReal_le_ofReal (H.gradient_bound (by positivity : 0 < (2:ℝ)^j) hv x)
    rw [ENNReal.ofReal_mul H.nonneg,ofReal_norm,ofReal_norm] at h
    exact pow_le_pow_left' h 2
  · have hh : ‖v x‖ ∉ Ioo ((2:ℝ)^j) (2*2^j) := by
      rw [← hz]
      exact fun he => hx (Ioo_subset_Ico_self he)
    dsimp only
    rw [H.gradient_zero (by positivity) hv hh]
    simp

end Profile
end Curvature.Lorentz
