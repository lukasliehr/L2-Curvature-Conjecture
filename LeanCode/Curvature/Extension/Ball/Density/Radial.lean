import Curvature.Extension.Ball.Density.Calculus

/-!
# Differential bounds for the reflected radius

The unit direction and radius satisfy the identity expressing the
displacement as their product. Differentiating this identity keeps the
radial and orthogonal contributions separate. The second derivative
bounds below are needed only on pairs of unit coordinate directions.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {c x : Domain d} {R j : ℝ}

namespace Radial

def shift (c x : Domain d) := x - c

def radius (c x : Domain d) := ‖x-c‖

def unit (c x : Domain d) := ‖x-c‖⁻¹ • (x-c)

theorem shift_smooth (c : Domain d) : ContDiff ℝ ∞ (shift c) :=
  contDiff_id.sub contDiff_const

theorem shift_deriv (c x : Domain d) : fderiv ℝ (shift c) x = ContinuousLinearMap.id ℝ _ :=
  ((hasFDerivAt_id x).sub_const c).fderiv

theorem shift_H (c x : Domain d) : H (shift c) x = 0 := by
  simp only [H, show fderiv ℝ (shift c) = fun _ ↦ ContinuousLinearMap.id ℝ _ from
    funext (shift_deriv c)]
  exact (hasFDerivAt_const _ _).fderiv

theorem radius_pos (h : x-c ≠ 0) : 0 < radius c x := norm_pos_iff.mpr h

theorem radius_smooth (h : x-c ≠ 0) : ContDiffAt ℝ ∞ (radius c) x :=
  (shift_smooth c).contDiffAt.norm ℝ h

theorem unit_smooth (h : x-c ≠ 0) : ContDiffAt ℝ ∞ (unit c) x :=
  ((radius_smooth h).inv (radius_pos h).ne').smul (shift_smooth c).contDiffAt

theorem unit_norm (h : x-c ≠ 0) : ‖unit c x‖ = 1 := by
  rw [unit, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem radius_unit (c : Domain d) : radius c • unit c = shift c := by
  funext y
  by_cases h : y-c = 0
  · simp [radius, unit, shift, h]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

theorem radius_deriv (h : x-c ≠ 0) (v : Domain d) :
    fderiv ℝ (radius c) x v = ⟪unit c x, v⟫ := by
  have hr := (df (radius_smooth h)).hasFDerivAt
  have h₁ := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).norm_sq
  have h₂ := hr.mul hr
  have he : (radius c * radius c) = (fun z : Domain d ↦ ‖id z - c‖ ^ 2) := by
    funext z
    rw [sq]
    rfl
  rw [he] at h₂
  have hd := DFunLike.congr_fun (h₂.unique h₁) v
  simp [radius, two_smul] at hd
  rw [unit, real_inner_smul_left, inner_sub_left]
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr h)
  rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr h)]
  linarith

theorem unit_deriv (h : x-c ≠ 0) (v : Domain d) :
    radius c x • fderiv ℝ (unit c) x v = v - ⟪unit c x, v⟫ • unit c x := by
  have he := fderiv_smul (df (radius_smooth h)) (df (unit_smooth h))
  rw [radius_unit, shift_deriv] at he
  rw [eq_sub_iff_add_eq]
  have hw := DFunLike.congr_fun he.symm v
  simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, radius_deriv h,
    ContinuousLinearMap.id_apply] using hw

theorem orthogonal (h : x-c ≠ 0) (v : Domain d) :
    ⟪fderiv ℝ (unit c) x v, unit c x⟫ = 0 := by
  apply (mul_left_cancel₀ (radius_pos h).ne')
  rw [← real_inner_smul_left, unit_deriv h, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, unit_norm h, real_inner_comm v]
  ring

theorem component_norm (h : x-c ≠ 0) (v : Domain d) (a b : ℝ) :
    ‖a • fderiv ℝ (unit c) x v + b • unit c x‖ ^ 2 =
      (a * ‖fderiv ℝ (unit c) x v‖) ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, orthogonal h,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, unit_norm h, mul_one,
    mul_pow, sq_abs, sq_abs]
  ring

theorem norm_split (h : x-c ≠ 0) (v : Domain d) :
    ‖v‖ ^ 2 = (radius c x * ‖fderiv ℝ (unit c) x v‖) ^ 2 + ⟪unit c x, v⟫ ^ 2 := by
  rw [← component_norm h, unit_deriv h, sub_add_cancel]

theorem unit_deriv_bound (h : x-c ≠ 0) {v : Domain d} (hv : ‖v‖ = 1) :
    ‖fderiv ℝ (unit c) x v‖ ≤ 1 / radius c x := by
  rw [le_div_iff₀ (radius_pos h), mul_comm]
  exact le_of_sq_le_sq (by nlinarith [norm_split h v, sq_nonneg ⟪unit c x, v⟫]) zero_le_one

theorem radius_H (h : x-c ≠ 0) (v w : Domain d) :
    H (radius c) x v w = ⟪fderiv ℝ (unit c) x v, w⟫ := by
  have he : (fun y ↦ fderiv ℝ (radius c) y w) =ᶠ[𝓝 x] fun y ↦ ⟪unit c y, w⟫ := by
    filter_upwards [(continuous_id.sub continuous_const).continuousAt
      (isOpen_ne.mem_nhds h)] with y hy using radius_deriv hy w
  rw [← H_apply (radius_smooth h), he.fderiv_eq,
    fderiv_inner_apply ℝ (df (unit_smooth h)) (differentiableAt_const w)]
  simp

theorem unit_H_bound (h : x-c ≠ 0) {v w : Domain d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    radius c x * ‖H (unit c) x v w‖ ≤ 3 / radius c x := by
  have he := H_smul (radius_smooth h) (unit_smooth h) v w
  rw [radius_unit, shift_H] at he
  have he' : radius c x • H (unit c) x v w =
      -(fderiv ℝ (radius c) x v • fderiv ℝ (unit c) x w +
        (fderiv ℝ (radius c) x w • fderiv ℝ (unit c) x v + H (radius c) x v w • unit c x)) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc, ← he]; rfl)
  have hr (u : Domain d) (hu : ‖u‖ = 1) : ‖fderiv ℝ (radius c) x u‖ ≤ 1 := by
    rw [radius_deriv h, Real.norm_eq_abs]
    simpa [unit_norm h, hu] using abs_real_inner_le_norm (unit c x) u
  have hb : ‖H (radius c) x v w‖ ≤ 1 / radius c x := by
    rw [radius_H h, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hw, mul_one]; exact unit_deriv_bound h hv)
  have hd (u z : Domain d) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
      ‖fderiv ℝ (radius c) x u • fderiv ℝ (unit c) x z‖ ≤ 1 / radius c x := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hr u hu)).trans (unit_deriv_bound h hz)
  rw [← Real.norm_of_nonneg (radius_pos h).le, ← norm_smul, he', norm_neg,
    Real.norm_of_nonneg (radius_pos h).le]
  have hl : ‖H (radius c) x v w • unit c x‖ ≤ 1 / radius c x := by
    rw [norm_smul, unit_norm h, mul_one]
    exact hb
  refine (norm_add_le _ _).trans ((add_le_add (hd v w hv hw)
    ((norm_add_le _ _).trans (add_le_add (hd w v hw hv) hl))).trans_eq ?_)
  ring

theorem P_eq (j R : ℝ) (c : Domain d) :
    P j c R = fun y ↦ c + (((j+1)*R) • unit c - j • shift c) y := by
  funext y
  rw [P, ← radius_unit c]
  change c + (R - j * (radius c y - R)) • unit c y =
    c + (((j+1)*R) • unit c y - j • (radius c y • unit c y))
  module

theorem P_deriv (h : x-c ≠ 0) (j R : ℝ) (v : Domain d) :
    fderiv ℝ (P j c R) x v =
      (R - j * (radius c x - R)) • fderiv ℝ (unit c) x v +
      (-j * ⟪unit c x, v⟫) • unit c x := by
  have hu := df (unit_smooth h)
  have hs := df (shift_smooth c).contDiffAt (x := x)
  rw [P_eq, fderiv_const_add, fderiv_sub (hu.const_smul _) (hs.const_smul _),
    fderiv_const_smul hu, fderiv_const_smul hs, shift_deriv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  have he := (eq_sub_iff_add_eq.mp (unit_deriv h v))
  calc
    _ = ((j+1)*R) • fderiv ℝ (unit c) x v -
        j • (radius c x • fderiv ℝ (unit c) x v + ⟪unit c x,v⟫ • unit c x) := by rw [he]
    _ = _ := by module

theorem P_H (h : x-c ≠ 0) (j R : ℝ) :
    H (P j c R) x = ((j+1)*R) • H (unit c) x := by
  have hu := unit_smooth h
  have hs := (shift_smooth c).contDiffAt (x := x)
  have hconst (g : Domain d → Domain d) :
      H (fun y ↦ c + g y) x = H g x := by
    unfold H
    rw [show fderiv ℝ (fun y ↦ c + g y) = fderiv ℝ g from
      funext fun _ ↦ fderiv_const_add c]
  have h₁ : ContDiffAt ℝ ∞ (((j+1)*R) • unit c) x := hu.const_smul ((j+1)*R)
  have h₂ : ContDiffAt ℝ ∞ (j • shift c) x := hs.const_smul j
  rw [P_eq, hconst, H_sub h₁ h₂, H_const_smul hu,
    H_const_smul hs, shift_H, smul_zero, sub_zero]

end Radial
open Radial

theorem P_deriv_bound (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2) (hx : x ∈ shell c R) :
    ‖fderiv ℝ (P j c R) x‖ ≤ 2 := by
  have h := norm_pos_iff.mp (hR.trans hx.1)
  have hr : R < radius c x := hx.1
  obtain ⟨hl, hh, -⟩ := radius_bounds hR hj hj' (r := radius c x) hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [P_deriv h, component_norm h, mul_pow (2:ℝ), norm_split h v, mul_pow (-j), neg_sq,
    mul_add]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) _
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hj' _) (sq_nonneg _)

theorem P_H_bound (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2) (hx : x ∈ shell c R)
    {v w : Domain d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖H (P j c R) x v w‖ ≤ 18 / R := by
  have h := norm_pos_iff.mp (hR.trans hx.1)
  have hr : R < radius c x := hx.1
  rw [P_H h, smul_apply, smul_apply, norm_smul,
    Real.norm_of_nonneg (by nlinarith : 0 ≤ (j+1)*R)]
  calc
    _ ≤ 3 * (radius c x * ‖H (unit c) x v w‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    _ ≤ 3 * (3 / radius c x) := mul_le_mul_of_nonneg_left (unit_H_bound h hv hw) (by norm_num)
    _ ≤ 18 / R := by rw [← mul_div_assoc]; exact div_le_div₀ (by norm_num) (by norm_num) hR hr.le

end Curvature.Extension.Ball.Density
