import Curvature.Extension.Ball.Density.Array
import Curvature.Extension.Ball.Density.Radial

/-!
# Pointwise derivative estimates of the two reflected terms

The first and second derivatives are measured in their full ordered
Euclidean arrays. Each second derivative has two mixed product terms.
The factor of the dimension enters only through the second derivative
of the reflection, which has a separate bound for each of the d² entries.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f g : Domain d → E} {r : Domain d → ℝ} {c x : Domain d} {R j : ℝ}

section Calculus
variable [NormedSpace ℝ E]

theorem D₁_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    D₁ (f-g) x = D₁ f x - D₁ g x := by
  rw [D₁, fderiv_sub (df hf) (df hg)]
  rfl

theorem D₂_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    D₂ (f-g) x = D₂ f x - D₂ g x := by
  change second (H (f-g) x) = _
  rw [H_sub hf hg]
  rfl

theorem D₁_const_smul (hf : ContDiffAt ℝ ∞ f x) (a : ℝ) :
    D₁ (a • f) x = a • D₁ f x := by
  rw [D₁, fderiv_const_smul (df hf)]
  rfl

theorem D₂_const_smul (hf : ContDiffAt ℝ ∞ f x) (a : ℝ) :
    D₂ (a • f) x = a • D₂ f x := by
  change second (H (a • f) x) = _
  rw [H_const_smul hf]
  rfl

theorem D₁_smul_bound (hr : ContDiffAt ℝ ∞ r x) (hf : ContDiffAt ℝ ∞ f x) :
    ‖D₁ (r • f) x‖ ≤ ‖r x‖ * ‖D₁ f x‖ + ‖D₁ r x‖ * ‖f x‖ := by
  have he : D₁ (r • f) x = r x • D₁ f x + row (fun i ↦ D₁ r x i • f x) := by
    rw [D₁, fderiv_smul (df hr) (df hf)]
    rfl
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, row_smul]
  rfl

theorem D₂_smul_bound (hr : ContDiffAt ℝ ∞ r x) (hf : ContDiffAt ℝ ∞ f x) :
    ‖D₂ (r • f) x‖ ≤ ‖r x‖ * ‖D₂ f x‖ + 2 * ‖D₁ r x‖ * ‖D₁ f x‖ +
      ‖D₂ r x‖ * ‖f x‖ := by
  let B := fun i j ↦ D₁ r x i • D₁ f x j
  let C := fun i j ↦ D₂ r x i j • f x
  have he : D₂ (r • f) x = (r x • D₂ f x + block B) + (block (fun i j ↦ B j i) + block C) := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    exact H_smul hr hf (axis i) (axis j)
  have hB : ‖block B‖ = ‖D₁ r x‖ * ‖D₁ f x‖ :=
    block_product (D₁ r x).ofLp (D₁ f x).ofLp
  have hC : ‖block C‖ = ‖D₂ r x‖ * ‖f x‖ :=
    block_smul (fun i j ↦ D₂ r x i j) (f x)
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq ?_)
  rw [norm_smul, block_flip B, hB, hC]
  ring

end Calculus

namespace Cutoff
variable (χ : Cutoff d)

theorem scaled_D₁ (hR : 0 < R) (c x : Domain d) : ‖D₁ (χ.scaled c R) x‖ ≤ χ.A₁ / R := by
  let A := R⁻¹ • Radial.shift c
  have ha := ((Radial.shift_smooth c).differentiable (by simp) x)
  have he : D₁ (χ.scaled c R) x = R⁻¹ • D₁ χ.η (A x) := by
    change first (fderiv ℝ (χ.η ∘ A) x) = _
    have hd : DifferentiableAt ℝ A x := ha.const_smul _
    rw [fderiv_comp _ (df χ.smooth.contDiffAt) hd]
    have hA : fderiv ℝ A x = R⁻¹ • ContinuousLinearMap.id ℝ _ := by
      rw [show A = _ from rfl, fderiv_const_smul ha, Radial.shift_deriv]
    rw [hA]
    apply PiLp.ext
    intro i
    exact map_smul (fderiv ℝ χ.η (A x)) R⁻¹ (axis i)
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (χ.D₁_le _) (by positivity)

theorem scaled_D₂ (hR : 0 < R) (c x : Domain d) : ‖D₂ (χ.scaled c R) x‖ ≤ χ.A₂ / R ^ 2 := by
  let A := R⁻¹ • Radial.shift c
  have ha := (Radial.shift_smooth c).contDiffAt (x := x)
  have hd : ContDiffAt ℝ ∞ A x := ha.const_smul R⁻¹
  have hA : fderiv ℝ A x = R⁻¹ • ContinuousLinearMap.id ℝ _ := by
    rw [show A = _ from rfl, fderiv_const_smul (df ha), Radial.shift_deriv]
  have hA' : H A x = 0 := by
    rw [show A = _ from rfl, H_const_smul ha, Radial.shift_H, smul_zero]
  have he : D₂ (χ.scaled c R) x = (R ^ 2)⁻¹ • D₂ χ.η (A x) := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    change H (χ.η ∘ A) x (axis i) (axis j) = (R ^ 2)⁻¹ • H χ.η (A x) (axis i) (axis j)
    rw [H_comp χ.smooth.contDiffAt hd, hA, hA', ← inv_pow, sq, mul_smul]
    simp
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (χ.D₂_le _) (by positivity)

end Cutoff

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem D₁_comp_P (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hx : x ∈ shell c R) (hf : ContDiffAt ℝ ∞ f (P j c R x)) :
    ‖D₁ (f ∘ P j c R) x‖ ≤ 2 * ‖D₁ f (P j c R x)‖ := by
  rw [D₁, fderiv_comp x (df hf) (df (P_smooth j R (norm_pos_iff.mp (hR.trans hx.1))))]
  exact first_comp_le _ (P_deriv_bound hR hj hj' hx)

theorem D₂_comp_P (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hx : x ∈ shell c R) (hf : ContDiffAt ℝ ∞ f (P j c R x)) :
    ‖D₂ (f ∘ P j c R) x‖ ≤ 4 * ‖D₂ f (P j c R x)‖ +
      (18*d/R) * ‖D₁ f (P j c R x)‖ := by
  let y := P j c R x
  let A := fderiv ℝ f y
  let L := fderiv ℝ (P j c R) x
  let B := fun i k ↦ H f y (L (axis i)) (L (axis k))
  let C := fun i k ↦ A (H (P j c R) x (axis i) (axis k))
  have he : D₂ (f ∘ P j c R) x = block C + block B := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro k
    exact H_comp hf (P_smooth j R (norm_pos_iff.mp (hR.trans hx.1))) (axis i) (axis k)
  have hC : ‖block C‖ ≤ d * (‖first A‖ * (18 / R)) :=
    block_le (by positivity) C fun i k ↦ (norm_apply_le_first _ _).trans
      (mul_le_mul_of_nonneg_left (P_H_bound hR hj hj' hx (norm_axis i) (norm_axis k))
        (norm_nonneg _))
  rw [he, add_comm (block C)]
  refine (norm_add_le _ _).trans (add_le_add (second_comp_le (H f y) (P_deriv_bound hR hj hj' hx))
    (hC.trans_eq ?_))
  change _ = _ * ‖first A‖
  ring

namespace Cutoff

variable (χ : Cutoff d)

def piece (j : ℝ) (c : Domain d) (R : ℝ) (f : Domain d → E) :=
  χ.scaled c R • (f ∘ P j c R)

omit [FiniteDimensional ℝ E] in
theorem outside_eq (c : Domain d) (R : ℝ) (f : Domain d → E) :
    χ.outside c R f = (3:ℝ) • χ.piece 1 c R f - (2:ℝ) • χ.piece 2 c R f := by
  funext x
  simp only [outside, piece, Pi.sub_apply, Pi.smul_apply, smul_sub]
  rw [smul_comm (χ.scaled c R x) (3:ℝ), smul_comm (χ.scaled c R x) (2:ℝ)]
  rfl

omit [FiniteDimensional ℝ E] in
theorem piece_smooth (hR : 0 < R) (j : ℝ)
    (hx : x ∈ shell c R) (hf : ContDiff ℝ ∞ f) : ContDiffAt ℝ ∞ (χ.piece j c R f) x :=
  (χ.scaled_smooth _ _).contDiffAt.smul
    (hf.contDiffAt.comp x (P_smooth _ _ (norm_pos_iff.mp (hR.trans hx.1))))

theorem piece_D₁ (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hx : x ∈ shell c R) (hf : ContDiff ℝ ∞ f) :
    ‖D₁ (χ.piece j c R f) x‖ ≤ 2 * ‖D₁ f (P j c R x)‖ + (χ.A₁/R) * ‖f (P j c R x)‖ := by
  have h := D₁_smul_bound (χ.scaled_smooth c R).contDiffAt
    (hf.contDiffAt.comp x (P_smooth j R (norm_pos_iff.mp (hR.trans hx.1))))
  have he : ‖χ.scaled c R x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (χ.scaled_range c R x).1]
    exact (χ.scaled_range c R x).2
  exact h.trans (add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) he).trans (D₁_comp_P hR hj hj' hx hf.contDiffAt))
    (mul_le_mul_of_nonneg_right (χ.scaled_D₁ hR _ _) (norm_nonneg _)))

theorem piece_D₂ (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hx : x ∈ shell c R) (hf : ContDiff ℝ ∞ f) :
    ‖D₂ (χ.piece j c R f) x‖ ≤ 4 * ‖D₂ f (P j c R x)‖ +
      ((4*χ.A₁+18*d)/R) * ‖D₁ f (P j c R x)‖ + (χ.A₂/R^2) * ‖f (P j c R x)‖ := by
  have h := D₂_smul_bound (χ.scaled_smooth c R).contDiffAt
    (hf.contDiffAt.comp x (P_smooth j R (norm_pos_iff.mp (hR.trans hx.1))))
  have he : ‖χ.scaled c R x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (χ.scaled_range c R x).1]
    exact (χ.scaled_range c R x).2
  have hA := χ.A₁_nonneg
  refine h.trans ((add_le_add (add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) he).trans (D₂_comp_P hR hj hj' hx hf.contDiffAt))
    (mul_le_mul (mul_le_mul_of_nonneg_left (χ.scaled_D₁ hR _ _) (by norm_num : (0:ℝ) ≤ 2))
      (D₁_comp_P hR hj hj' hx hf.contDiffAt) (norm_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_right (χ.scaled_D₂ hR _ _) (norm_nonneg _))).trans_eq ?_)
  simp only [Function.comp_apply]
  ring

end Cutoff
end Curvature.Extension.Ball.Density
