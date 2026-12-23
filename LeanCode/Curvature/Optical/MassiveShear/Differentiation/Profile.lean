import Curvature.Optical.MassiveShear.Symbols.Order

/-!
# Dilated weights on the plane

For `st:a19-massive-shear:differentiation`. The functions `1/r` and `y/r` with `r = (1+|y|²)^{1/2}`
solve a polynomial system, so every smooth function of them has bounded derivatives of all orders.
The weight `r(εy)` is comparable with `r(y)`, and its logarithmic gradient has size `ε`.
-/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)

/-- Smooth functions of a bounded solution of a smooth autonomous system have bounded
derivatives. -/
theorem closed_bounds {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {h : Y → E} {R : ℝ} (hb : ∀ x, ‖h x‖ ≤ R)
    {Φ : E → Y →L[ℝ] E} (hΦ : ContDiff ℝ ∞ Φ) (hd : ∀ x, HasFDerivAt h (Φ (h x)) x) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E → F}, ContDiff ℝ ∞ Ψ →
      ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (fun x => Ψ (h x)) x‖ ≤ C := by
  induction n with
  | zero =>
    intro F _ _ Ψ hΨ
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      hΨ.continuous.continuousOn
    refine ⟨C,fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hC _ (mem_closedBall_zero_iff.mpr (hb x))
  | succ n ih =>
    intro F _ _ Ψ hΨ
    have h₁ : fderiv ℝ (fun x => Ψ (h x)) = fun x => (fderiv ℝ Ψ (h x)).comp (Φ (h x)) :=
      funext fun x => (((hΨ.differentiable (by simp)) (h x)).hasFDerivAt.comp x (hd x)).fderiv
    obtain ⟨C,hC⟩ := ih (Ψ := fun e => (fderiv ℝ Ψ e).comp (Φ e))
      ((hΨ.fderiv_right (m := ∞) (by simp)).clm_comp hΦ)
    refine ⟨C,fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,h₁]
    exact hC x

/-- The pair `(1/r,y/r)`. -/
def profile (y : X) : ℝ × X := ((weight y)⁻¹,(weight y)⁻¹ • y)

theorem weight_smooth : ContDiff ℝ ∞ (weight : X → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

theorem weight_fderiv (y : X) :
    HasFDerivAt (weight : X → ℝ) ((weight y)⁻¹ • innerSL ℝ y) y := by
  have h₁ := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1).sqrt
    (by positivity : (1:ℝ) + ‖y‖^2 ≠ 0))
  refine h₁.congr_fderiv ?_
  have h₂ := (weight_pos y).ne'
  ext1 v
  simp only [smul_apply,innerSL_apply_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  change 1 / (2 * weight y) * (2 * ⟪y,v⟫) = _
  field_simp

/-- The right-hand side of the system for the profile. -/
def profileL (p : ℝ × X) : X →L[ℝ] ℝ × X :=
  (-(p.1^2) • innerSL ℝ p.2).prod (p.1 • ContinuousLinearMap.id ℝ X -
    p.1 • (innerSL ℝ p.2).smulRight p.2)

theorem profileL_smooth : ContDiff ℝ ∞ profileL := by
  have h₁ : ContDiff ℝ ∞ fun p : ℝ × X => innerSL ℝ p.2 := (innerSL ℝ).contDiff.comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × X => -(p.1^2) • innerSL ℝ p.2 :=
    (contDiff_fst.pow 2).neg.smul h₁
  have h₃ : ContDiff ℝ ∞ fun p : ℝ × X => p.1 • ContinuousLinearMap.id ℝ X -
      p.1 • (innerSL ℝ p.2).smulRight p.2 :=
    (contDiff_fst.smul contDiff_const).sub (contDiff_fst.smul (h₁.smulRight contDiff_snd))
  exact (ContinuousLinearMap.prodₗᵢ ℝ).contDiff.comp (h₂.prodMk h₃)

theorem profile_le (y : X) : ‖profile y‖ ≤ 1 := by
  have h₁ := weight_pos y
  refine max_le ?_ ?_
  · change ‖(weight y)⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr h₁.le)]
    exact inv_le_one_of_one_le₀ (one_le_weight y)
  · change ‖(weight y)⁻¹ • y‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h₁.le),inv_mul_le_iff₀ h₁,mul_one]
    exact norm_le_weight y

theorem profile_fderiv (y : X) : HasFDerivAt profile (profileL (profile y)) y := by
  have h₀ := (weight_pos y).ne'
  have h₁ : HasFDerivAt (fun y : X => (weight y)⁻¹)
      (-((weight y)⁻¹^2) • innerSL ℝ ((weight y)⁻¹ • y)) y := by
    refine ((hasDerivAt_inv h₀).comp_hasFDerivAt y (weight_fderiv y)).congr_fderiv ?_
    rw [map_smul,smul_smul,smul_smul,inv_pow]
  refine h₁.prodMk ((h₁.smul (hasFDerivAt_id y)).congr_fderiv ?_)
  ext1 v
  simp only [add_apply,smul_apply,sub_apply,ContinuousLinearMap.smulRight_apply,profile,
    ContinuousLinearMap.id_apply,innerSL_apply_apply,smul_smul,smul_eq_mul]
  rw [sub_eq_add_neg,← neg_smul]
  congr 2
  ring

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  have h₁ : ContDiff ℝ ∞ fun y : X => (weight y)⁻¹ :=
    weight_smooth.inv fun y => (weight_pos y).ne'
  exact h₁.prodMk (h₁.smul contDiff_id)

/-- The dilated weight. -/
def wide (ε : ℝ) (y : X) : ℝ := weight (ε • y)

theorem wide_pos (ε : ℝ) (y : X) : 0 < wide ε y := weight_pos _

theorem one_le_wide (ε : ℝ) (y : X) : 1 ≤ wide ε y := one_le_weight _

theorem wide_smooth (ε : ℝ) : ContDiff ℝ ∞ (wide ε) :=
  weight_smooth.comp (contDiff_const_smul ε)

theorem wide_le {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (y : X) : wide ε y ≤ weight y := by
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
  rw [norm_smul,Real.norm_of_nonneg h₀]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg y) h₁) 2

theorem weight_le_wide {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε ≤ 1) (y : X) :
    weight y ≤ ε⁻¹ * wide ε y := by
  rw [← div_eq_inv_mul,le_div_iff₀ h₀]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow,weight,Real.sq_sqrt (by positivity),norm_smul,Real.norm_of_nonneg h₀.le,mul_pow]
  nlinarith [sq_nonneg ‖y‖,pow_le_one₀ (n := 2) h₀.le h₁]

/-- A smooth function of the dilated profile has bounded derivatives. -/
theorem wide_bounds (ε : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : ℝ × X → F}
    (hΨ : ContDiff ℝ ∞ Ψ) (n : ℕ) :
    ∃ C : ℝ, ∀ y : X, ‖iteratedFDeriv ℝ n (fun y => Ψ (profile (ε • y))) y‖ ≤ C := by
  have h₁ : ContDiff ℝ ∞ fun p => ε • profileL p := profileL_smooth.const_smul ε
  refine closed_bounds (h := fun y => profile (ε • y)) (R := 1) (fun y => profile_le _)
    h₁ (fun y => ?_) n hΨ
  refine ((profile_fderiv (ε • y)).comp y ((hasFDerivAt_id y).const_smul ε)).congr_fderiv ?_
  ext1 v
  simp

theorem wide_fderiv (ε : ℝ) (y : X) :
    HasFDerivAt (wide ε) (ε • innerSL ℝ (profile (ε • y)).2) y := by
  refine ((weight_fderiv (ε • y)).comp y ((hasFDerivAt_id y).const_smul ε)).congr_fderiv ?_
  ext1 v
  simp only [ContinuousLinearMap.comp_apply,smul_apply,innerSL_apply_apply,profile,
    ContinuousLinearMap.id_apply,smul_eq_mul,inner_smul_left,inner_smul_right,conj_trivial]
  ring

/-- The logarithmic gradient of the dilated weight. -/
def slope (ε : ℝ) (w y : X) : ℝ := ε * ((profile (ε • y)).1 * ⟪(profile (ε • y)).2,w⟫)

theorem slope_eq (ε : ℝ) (w y : X) : fderiv ℝ (wide ε) y w = slope ε w y * wide ε y := by
  rw [(wide_fderiv ε y).fderiv,slope,smul_apply,innerSL_apply_apply,smul_eq_mul]
  have : (profile (ε • y)).1 * wide ε y = 1 := inv_mul_cancel₀ (wide_pos ε y).ne'
  linear_combination -(ε * ⟪(profile (ε • y)).2,w⟫) * this

theorem slope_le {ε : ℝ} (h₀ : 0 ≤ ε) (w y : X) : |slope ε w y| ≤ ε * ‖w‖ := by
  have h₁ := profile_le (ε • y)
  rw [slope,abs_mul,abs_mul,abs_of_nonneg h₀]
  refine mul_le_mul_of_nonneg_left ?_ h₀
  calc _ ≤ 1 * (1 * ‖w‖) := mul_le_mul ((norm_fst_le _).trans h₁)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_snd_le _).trans h₁) (norm_nonneg w))) (abs_nonneg _) zero_le_one
    _ = _ := by rw [one_mul,one_mul]

theorem slope_smooth (w : X) :
    ContDiff ℝ ∞ fun p : ℝ × X => p.1 * ⟪p.2,w⟫ :=
  contDiff_fst.mul (contDiff_snd.inner ℝ contDiff_const)

end Curvature.Optical.MassiveShear.Differentiation
