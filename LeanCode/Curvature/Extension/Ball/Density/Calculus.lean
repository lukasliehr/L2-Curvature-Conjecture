import Curvature.Extension.Ball.Density.Regular

/-!
# Slot formulas for the second derivative

These formulas keep the two slots ordered. They are used for both
the radial pullback and the cutoff multiplication.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Domain d → E} {r : Domain d → ℝ} {x : Domain d}

abbrev H (f : Domain d → E) := fderiv ℝ (fderiv ℝ f)

theorem df (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

theorem df' (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  df (hf.fderiv_right (by simp))

theorem df_near (hf : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by simp))).eventually
    (by simp)).mono fun _ h => h.differentiableAt one_ne_zero

theorem H_apply (hf : ContDiffAt ℝ ∞ f x) (v w : Domain d) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = H f x v w := by
  rw [fderiv_clm_apply (df' hf) (differentiableAt_const w)]
  simp [H]

theorem H_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    H (f - g) x = H f x - H g x := by
  have he : fderiv ℝ (f - g) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [df_near hf, df_near hg] with y hy hy'
    exact fderiv_sub hy hy'
  exact he.fderiv_eq.trans (fderiv_sub (df' hf) (df' hg))

theorem H_const_smul (hf : ContDiffAt ℝ ∞ f x) (a : ℝ) :
    H (a • f) x = a • H f x := by
  have he : fderiv ℝ (a • f) =ᶠ[𝓝 x] a • fderiv ℝ f :=
    (df_near hf).mono fun _ h => fderiv_const_smul h a
  exact he.fderiv_eq.trans (fderiv_const_smul (df' hf) a)

theorem H_smul (hr : ContDiffAt ℝ ∞ r x) (hf : ContDiffAt ℝ ∞ f x) (v w : Domain d) :
    H (r • f) x v w = (r x • H f x v w + fderiv ℝ r x v • fderiv ℝ f x w) +
      (fderiv ℝ r x w • fderiv ℝ f x v + H r x v w • f x) := by
  have he : (fun y => fderiv ℝ (r • f) y w) =ᶠ[𝓝 x]
      fun y => r y • fderiv ℝ f y w + fderiv ℝ r y w • f y := by
    filter_upwards [df_near hr, df_near hf] with y hy hy'
    rw [fderiv_smul hy hy']
    rfl
  have h₁ := (df' hf).clm_apply (differentiableAt_const w)
  have h₂ := (df' hr).clm_apply (differentiableAt_const w)
  rw [← H_apply (hr.smul hf), he.fderiv_eq]
  erw [
    fderiv_fun_add ((df hr).smul h₁) (h₂.smul (df hf)), fderiv_smul (df hr) h₁,
    fderiv_smul h₂ (df hf)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, H_apply hr, H_apply hf]

theorem H_comp {p : Domain d → Domain d}
    (hf : ContDiffAt ℝ ∞ f (p x)) (hp : ContDiffAt ℝ ∞ p x) (v w : Domain d) :
    H (f ∘ p) x v w = fderiv ℝ f (p x) (H p x v w) +
      H f (p x) (fderiv ℝ p x v) (fderiv ℝ p x w) := by
  have he : (fun y => fderiv ℝ (f ∘ p) y w) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (p y) (fderiv ℝ p y w) := by
    filter_upwards [df_near hp, hp.continuousAt.eventually (df_near hf)] with y hy hy'
    rw [fderiv_comp y hy' hy]
    rfl
  have h₁ : DifferentiableAt ℝ (fun y => fderiv ℝ f (p y)) x :=
    (df' hf).comp x (df hp)
  have h₂ := (df' hp).clm_apply (differentiableAt_const w)
  rw [← H_apply (hf.comp x hp), he.fderiv_eq, fderiv_clm_apply h₁ h₂,
    fderiv_fun_comp x (df' hf) (df hp)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, H_apply hp,
    ContinuousLinearMap.flip_apply, H]

end Curvature.Extension.Ball.Density
