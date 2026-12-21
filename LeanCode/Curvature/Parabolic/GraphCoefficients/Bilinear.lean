import Curvature.Parabolic.GraphSetting.Metric

/-!
# The induced metric as a perturbation of the identity

Estimate its bilinear form first and test against the output
vector to recover the Euclidean operator norm.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Real
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat form)
open Sobolev (Domain)

theorem point_inner (x y : Plane) (s t : ℝ) :
    ⟪point x s,point y t⟫ = ⟪x,y⟫ + s*t := by
  rw [PiLp.inner_apply,Fin.sum_univ_castSucc,PiLp.inner_apply]
  simp [mul_comm]

theorem lift_upper (p v : Plane) : ‖lift p v‖ ^ 2 ≤ (1 + ‖p‖^2) * ‖v‖^2 := by
  rw [lift_norm_sq,add_mul,one_mul,← mul_pow]
  exact add_le_add le_rfl ((sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p v) _))

theorem lift_product (p u v : Plane) :
    ‖lift p u‖ * ‖lift p v‖ ≤ (1 + ‖p‖^2) * (‖u‖ * ‖v‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq (1 + ‖p‖^2),mul_mul_mul_comm]
  exact mul_le_mul (lift_upper p u) (lift_upper p v) (sq_nonneg _) (by positivity)

theorem form_bound {n : ℕ} (G : Mat n) (u v : Domain n) :
    |form G u v| ≤ ‖euclideanOperator G‖ * (‖u‖ * ‖v‖) := by
  rw [form_inner,mul_left_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((euclideanOperator G).le_opNorm v) (norm_nonneg u))

theorem op_bound {n : ℕ} {G : Mat n} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u v, |form G u v| ≤ b * (‖u‖ * ‖v‖)) : ‖euclideanOperator G‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  let u := euclideanOperator G v
  change ‖u‖ ≤ _
  rcases (norm_nonneg u).eq_or_lt with he|he
  · rw [← he]
    positivity
  have hh := h u v
  rw [form_inner,show euclideanOperator G v = u from rfl,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),sq,mul_left_comm b] at hh
  exact le_of_mul_le_mul_left hh he

variable {G : Mat 3} {p : Plane} {e : ℝ}

theorem ambient_lower (hg : ‖euclideanOperator (G-1)‖ ≤ e) (u : Ambient) :
    (1-e) * ‖u‖^2 ≤ form G u u := by
  have h := (form_bound (G-1) u u).trans
    (mul_le_mul_of_nonneg_right hg (mul_self_nonneg ‖u‖))
  rw [form_sub,form_one,real_inner_self_eq_norm_sq,← sq] at h
  linarith only [(abs_le.mp h).1]

theorem gamma_lower (hg : ‖euclideanOperator (G-1)‖ ≤ e) (he : e ≤ 1) (p v : Plane) :
    (1-e) * ‖v‖^2 ≤ form (gamma G p) v v := by
  rw [gamma_form]
  refine le_trans ?_ (ambient_lower hg _)
  rw [lift_norm_sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sub_nonneg.mpr he)

theorem gamma_difference (G : Mat 3) (p u v : Plane) :
    form (gamma G p - 1) u v =
      ⟪p,u⟫ * ⟪p,v⟫ + form (G-1) (lift p u) (lift p v) := by
  rw [form_sub,form_sub,form_one,form_one,gamma_form,lift_apply,lift_apply,point_inner]
  ring

theorem gamma_error (hg : ‖euclideanOperator (G-1)‖ ≤ e) (hp : ‖p‖ ≤ 2*e) :
    ‖euclideanOperator (gamma G p - 1)‖ ≤ e * (4*e+1+4*e^2) := by
  have he := (norm_nonneg _).trans hg
  have hp' : ‖p‖^2 ≤ 4*e^2 := by
    simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hp 2
  refine op_bound (by positivity) fun u v => ?_
  have h₁ : |⟪p,u⟫ * ⟪p,v⟫| ≤ (4*e^2) * (‖u‖ * ‖v‖) := by
    rw [abs_mul]
    refine le_trans (mul_le_mul (abs_real_inner_le_norm p u) (abs_real_inner_le_norm p v)
      (abs_nonneg _) (by positivity)) ?_
    rw [mul_mul_mul_comm,← sq]
    exact mul_le_mul_of_nonneg_right hp' (by positivity)
  have h₂ : |form (G-1) (lift p u) (lift p v)| ≤ e * ((1+4*e^2) * (‖u‖ * ‖v‖)) :=
    (form_bound _ _ _).trans (mul_le_mul hg ((lift_product _ _ _).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hp') (by positivity))) (by positivity) he)
  rw [gamma_difference]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Curvature.Parabolic.Graph
