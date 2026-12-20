import Curvature.Sobolev.CoordinateSobolev
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The homogeneous Sobolev inequality in dimension three

Part (a) of `sc:fourier:sobolev-three`. The real inner product suffices
for differentiating the fourth power, also for complex-valued fields
regarded as real. The coordinate product is estimated before cancellation
to preserve the factor `4 / √3`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal Real RealInnerProductSpace

namespace Curvature.Sobolev

def S₃ : ℝ := 4 / √3

theorem S₃_pos : 0 < S₃ := by unfold S₃; positivity

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem eLpNorm_two_sq {f : Domain d → E} (hf : MemLp f 2) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness), ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x := ∫ x, ‖f x‖ ^ 2) (n := 2) (by positivity) (by decide)

theorem eLpNorm_gradient_sq {G : Domain d → Gradient d E} (hG : MemLp G 2) :
    (eLpNorm G 2 volume).toReal ^ 2 =
      ∑ j, (eLpNorm (fun x ↦ G x j) 2 volume).toReal ^ 2 := by
  have hj : ∀ j, MemLp (fun x ↦ G x j) 2 := memLp_piLp_iff.mp hG
  rw [eLpNorm_two_sq hG]
  simp_rw [eLpNorm_two_sq (hj _), gradient_norm_sq]
  exact integral_finsetSum _ fun j _ ↦
    (memLp_two_iff_integrable_sq_norm (hj j).1).mp (hj j)

private theorem product_bound (a : Fin 3 → ℝ) (ha : ∀ j, 0 ≤ a j) (b : ℝ)
    (hb : 0 ≤ b) (he : b ^ 2 = ∑ j, (a j) ^ 2) :
    (∏ j, a j) ^ (1 / 3 : ℝ) ≤ (√3)⁻¹ * b := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin 3 ↦ 1)
    (fun j ↦ (a j) ^ 2) (by simp) (by simp) (fun _ _ ↦ sq_nonneg _)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_ofNat, mul_one, Finset.prod_pow, ← he] at h
  have hp := Finset.prod_nonneg (s := Finset.univ) (f := a) fun i _ ↦ ha i
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_mul_natCast hp,
    Nat.cast_ofNat, one_div, mul_comm (3 : ℝ)⁻¹ (b ^ 2), ← div_eq_mul_inv]
  rw [← Real.rpow_natCast_mul hp, Nat.cast_ofNat] at h
  rwa [mul_comm (3 : ℝ)⁻¹ 2]

theorem gradient_product_bound {G : Domain 3 → Gradient 3 E} (hG : MemLp G 2) :
    (∏ j, eLpNorm (fun x ↦ G x j) 2 volume) ^ (1 / 3 : ℝ) ≤
      ENNReal.ofReal (√3)⁻¹ * eLpNorm G 2 volume := by
  have hj : ∀ j, MemLp (fun x ↦ G x j) 2 := memLp_piLp_iff.mp hG
  rw [← ENNReal.toReal_le_toReal
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.prod_ne_top fun j _ ↦ (hj j).2.ne))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.2.ne),
    ← ENNReal.toReal_rpow, ENNReal.toReal_prod, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by positivity)]
  exact product_bound _ (fun _ ↦ ENNReal.toReal_nonneg) _ ENNReal.toReal_nonneg
    (eLpNorm_gradient_sq hG)

section Gradient

variable [NormedSpace ℝ E] {f : Domain d → E}

/-- Classical gradient in the same Hilbert tuple as `HasWeakGradient`. -/
def classicalGradient (f : Domain d → E) (x : Domain d) : Gradient d E :=
  WithLp.toLp 2 fun j ↦ fderiv ℝ f x (axis j)

theorem classicalGradient_continuous (hf : ContDiff ℝ 1 f) : Continuous (classicalGradient f) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ E)).comp <| continuous_pi fun _ ↦
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem classicalGradient_compact (hK : HasCompactSupport f) :
    HasCompactSupport (classicalGradient f) :=
  (hK.fderiv ℝ).comp_left (g := fun D : Domain d →L[ℝ] E ↦
    (WithLp.toLp 2 fun j ↦ D (axis j) : Gradient d E)) (by ext; simp)

theorem classicalGradient_memLp (hf : ContDiff ℝ 1 f) (hK : HasCompactSupport f)
    (p : ℝ≥0∞) : MemLp (classicalGradient f) p :=
  (classicalGradient_continuous hf).memLp_of_hasCompactSupport (classicalGradient_compact hK)

end Gradient

variable [InnerProductSpace ℝ E] {f : Domain 3 → E}

theorem norm_four_derivative (hf : ContDiff ℝ 1 f) (x u : Domain 3) :
    ‖fderiv ℝ (fun y ↦ ‖f y‖ ^ 4) x u‖ ≤ 4 * ‖f x‖ ^ 3 * ‖fderiv ℝ f x u‖ := by
  have he : fderiv ℝ (fun y ↦ ‖f y‖ ^ 4) x u = 4 * ‖f x‖ ^ 2 * ⟪f x, fderiv ℝ f x u⟫ := by
    have hh := ((hf.differentiable one_ne_zero x).hasFDerivAt.norm_sq.pow 2).fderiv
    rw [show (fun y ↦ ‖f y‖ ^ 4) = (fun y ↦ (‖f y‖ ^ 2) ^ 2) by ext; ring, hh]
    norm_num [ContinuousLinearMap.comp_apply, nsmul_eq_mul, innerSL_apply_apply]
    ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * ‖f x‖ ^ 2)]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans_eq
    (by ring)

omit [InnerProductSpace ℝ E] in
private theorem norm_pow (n : ℕ) (hn : 0 < n) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ ‖f x‖ ^ n) p volume = eLpNorm f (p * n) volume ^ n := by
  simpa only [Real.rpow_natCast, ENNReal.rpow_natCast, ENNReal.ofReal_natCast] using
    eLpNorm_norm_rpow (p := p) (μ := volume) f (Nat.cast_pos.mpr hn)

theorem norm_four_derivative_L1 (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ ‖f y‖ ^ 4) x (axis j)) 1 volume ≤
      4 * eLpNorm f 6 volume ^ 3 * eLpNorm (fun x ↦ fderiv ℝ f x (axis j)) 2 volume := by
  let d := fun x ↦ fderiv ℝ f x (axis j)
  let a := fun x ↦ ‖f x‖ ^ 3
  have hc : Continuous d := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ha : Continuous a := hf.continuous.norm.pow 3
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := volume)
    hc.aestronglyMeasurable ha.aestronglyMeasurable
  calc
    _ ≤ eLpNorm ((4 : ℝ) • (a • d)) 1 volume := by
      apply eLpNorm_mono
      intro x
      change _ ≤ ‖(4 : ℝ) • (a x • d x)‖
      simp only [norm_smul, a, d, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        Real.norm_of_nonneg (by positivity : 0 ≤ ‖f x‖ ^ 3), ← mul_assoc]
      exact norm_four_derivative hf _ _
    _ ≤ ‖(4 : ℝ)‖ₑ * (eLpNorm a 2 volume * eLpNorm d 2 volume) := by
      rw [eLpNorm_const_smul]
      exact mul_le_mul_right hh _
    _ = _ := by
      rw [Real.enorm_of_nonneg (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc]
      unfold a
      rw [norm_pow _ (by decide)]
      norm_num [d]

/-- `sc:fourier:S3` for compactly supported C¹ functions. -/
theorem sobolev_three_smooth (hf : ContDiff ℝ 1 f) (hK : HasCompactSupport f) :
    eLpNorm f 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm (classicalGradient f) 2 volume := by
  have h6 : MemLp f 6 := hf.continuous.memLp_of_hasCompactSupport hK
  by_cases h0 : eLpNorm f 6 volume = 0
  · rw [h0]
    exact zero_le
  have hw : ContDiff ℝ 1 (fun x ↦ ‖f x‖ ^ 4) := by
    simpa only [← pow_mul] using (hf.norm_sq ℝ).pow 2
  have hk : HasCompactSupport (fun x ↦ ‖f x‖ ^ 4) :=
    hK.comp_left (g := fun a ↦ ‖a‖ ^ 4) (by simp)
  have he : eLpNorm (fun x ↦ ‖f x‖ ^ 4) (3 / 2) volume = eLpNorm f 6 volume ^ 4 := by
    rw [norm_pow _ (by decide), Nat.cast_ofNat, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by finiteness)]
    norm_num
  have h := coordinate_sobolev hw hk
  rw [he, ENNReal.prod_rpow_of_nonneg (by norm_num)] at h
  have hG := gradient_product_bound (classicalGradient_memLp hf hK 2)
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero 3 h0) (ENNReal.pow_ne_top h6.2.ne)).mp
  calc
    _ = eLpNorm f 6 volume ^ 4 := (pow_succ _ 3).symm
    _ ≤ _ := h
    _ ≤ (∏ j : Fin 3, 4 * eLpNorm f 6 volume ^ 3 *
        eLpNorm (fun x ↦ fderiv ℝ f x (axis j)) 2 volume) ^ (1 / 3 : ℝ) :=
      ENNReal.rpow_le_rpow (Finset.prod_le_prod' fun j _ ↦ norm_four_derivative_L1 hf j)
        (by norm_num)
    _ = 4 * eLpNorm f 6 volume ^ 3 *
        (∏ j, eLpNorm (fun x ↦ classicalGradient f x j) 2 volume) ^ (1 / 3 : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rw [show (1 / 3 : ℝ) = (↑(3 : ℕ) : ℝ)⁻¹ by norm_num, ENNReal.pow_rpow_inv_natCast (by decide)]
      rfl
    _ ≤ _ := by
      apply (mul_le_mul_right hG _).trans_eq
      rw [S₃, div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      ring

end Curvature.Sobolev
