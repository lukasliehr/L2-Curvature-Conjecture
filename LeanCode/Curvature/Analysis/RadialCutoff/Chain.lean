import Curvature.Analysis.RadialCutoff.Profile

/-!
# The scalar composition rule in ordered Cartesian coordinates
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.RadialCutoff

open Sobolev Extension.Ball.Density Extension.Ball.Density.Radial

variable {d : ℕ} {x : Domain d} {f : Domain d → ℝ} {g : ℝ → ℝ}

theorem first_chain (hg : ContDiff ℝ ∞ g) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (g ∘ f) x = deriv g (f x) • fderiv ℝ f x :=
  (((hg.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hf.hasFDerivAt).fderiv

theorem second_chain (hg : ContDiff ℝ ∞ g) (hf : ContDiffAt ℝ ∞ f x)
    (v w : Domain d) :
    H (g ∘ f) x v w = deriv (deriv g) (f x) * (fderiv ℝ f x v * fderiv ℝ f x w) +
      deriv g (f x) * H f x v w := by
  have he : (fun y => fderiv ℝ (g ∘ f) y w) =ᶠ[𝓝 x]
      fun y => (deriv g ∘ f) y * fderiv ℝ f y w := by
    filter_upwards [df_near hf] with y hy
    rw [first_chain hg hy]
    rfl
  have hg' : ContDiff ℝ ∞ (deriv g) := (hg.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'
  have h₁ := ((hg'.comp_contDiffAt x hf).differentiableAt (by simp))
  have h₂ := (df' hf).clm_apply (differentiableAt_const w)
  rw [← H_apply (hg.contDiffAt.comp x hf), he.fderiv_eq, fderiv_fun_mul h₁ h₂,
    first_chain hg' (df hf)]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, H_apply hf]
  ring

theorem gradient_chain (hg : ContDiff ℝ ∞ g) (hf : ContDiffAt ℝ ∞ f x) :
    ‖D₁ (g ∘ f) x‖ = ‖deriv g (f x)‖ * ‖D₁ f x‖ := by
  have he : D₁ (g ∘ f) x = deriv g (f x) • D₁ f x := by
    rw [D₁, first_chain hg (df hf)]
    rfl
  rw [he, norm_smul]

theorem hessian_chain (hg : ContDiff ℝ ∞ g) (hf : ContDiffAt ℝ ∞ f x) :
    ‖D₂ (g ∘ f) x‖ ≤ ‖deriv (deriv g) (f x)‖ * ‖D₁ f x‖ ^ 2 +
      ‖deriv g (f x)‖ * ‖D₂ f x‖ := by
  let z := D₁ f x
  let V := block (fun i j => z i • z j)
  have he : D₂ (g ∘ f) x = deriv (deriv g) (f x) • V + deriv g (f x) • D₂ f x := by
    ext i j
    exact second_chain hg hf (axis i) (axis j)
  have hv : ‖V‖ = ‖D₁ f x‖ ^ 2 := by
    rw [sq]
    exact block_product z.ofLp z.ofLp
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, hv, norm_smul])

def rescaled (r a t : ℝ) : ℝ := χ₀ ((t-r) / a)

theorem rescaled_smooth (r a : ℝ) : ContDiff ℝ ∞ (rescaled r a) :=
  smooth_profile.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rescaled_deriv (r a t : ℝ) :
    deriv (rescaled r a) t = deriv χ₀ ((t-r)/a) * (1/a) :=
  (((smooth_profile.differentiable (by simp)) _).hasDerivAt.comp t
    (((hasDerivAt_id' t).sub_const r).div_const a)).deriv

theorem rescaled_second (r a t : ℝ) :
    deriv (deriv (rescaled r a)) t = deriv (deriv χ₀) ((t-r)/a) * (1/a)^2 := by
  have h := ((((smooth_deriv.differentiable (by simp)) _).hasDerivAt.comp t
    (((hasDerivAt_id' t).sub_const r).div_const a)).mul_const (1/a)).deriv
  rw [show deriv (rescaled r a) = _ from funext (rescaled_deriv r a), sq, ← mul_assoc]
  exact h

theorem gradient_bound {r a : ℝ} (ha : 0 < a) {c : Domain d} (h : x-c ≠ 0) :
    ‖D₁ (rescaled r a ∘ radius c) x‖ ≤ c₀ * a⁻¹ := by
  rw [gradient_chain (rescaled_smooth r a) (radius_smooth h),
    radius_gradient h, unit_norm h, mul_one, rescaled_deriv, norm_mul,
    one_div, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  exact mul_le_mul_of_nonneg_right ((first_le _).trans first_le_c₀) (inv_nonneg.mpr ha.le)

theorem hessian_bound {r a : ℝ} (ha : 0 < a) (hd : d ≤ 3) {c : Domain d} (h : x-c ≠ 0)
    (hr : a / 4 ≤ radius c x) :
    ‖D₂ (rescaled r a ∘ radius c) x‖ ≤ c₀ * (a⁻¹)^2 := by
  apply (hessian_chain (rescaled_smooth r a) (radius_smooth h)).trans
  rw [radius_gradient h, unit_norm h, one_pow, mul_one, rescaled_second, rescaled_deriv,
    norm_mul, norm_mul, one_div, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  calc
    _ ≤ secondSup * (a⁻¹)^2 + (firstSup * a⁻¹) * (4 * Real.sqrt 2 / a) :=
      add_le_add (mul_le_mul_of_nonneg_right (second_le _) (sq_nonneg _))
        (mul_le_mul (mul_le_mul_of_nonneg_right (first_le _) (by positivity))
          (radius_hessian_le hd h ha hr) (norm_nonneg _)
            (mul_nonneg first_nonneg (by positivity)))
    _ = (secondSup + firstSup * (4 * Real.sqrt 2)) * (a⁻¹)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right second_le_c₀ (sq_nonneg _)

end Curvature.RadialCutoff
