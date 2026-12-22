import Curvature.Optical.NormalRays.Symbol.Mixed

/-!
# Uniform signed symbol estimates

Lemma `st:fd031-1:symbol-derivatives`. The cubic denominator in
the second derivatives contributes the cube of the square root
of the ellipticity constant. Both mixed blocks use the same bound,
by transposition in the real Euclidean metric.
-/

open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical

namespace NormalBounds

variable (B : NormalBounds)

def κ := B.q₁ / (2 * √B.lower)
def bpp := B.upper / √B.lower + B.upper^2 / (√B.lower)^3
def bpx := B.q₁ / √B.lower + B.upper * B.q₁ / (2 * (√B.lower)^3)
def bxx := B.q₂ / (2 * √B.lower) + B.q₁^2 / (4 * (√B.lower)^3)

theorem κ_nonneg : 0 ≤ B.κ := div_nonneg B.q₁_nonneg (by positivity)

theorem bpp_pos : 0 < B.bpp := by
  have hl := B.lower_positive
  have hu := B.upper_positive
  unfold bpp
  positivity

theorem bpx_nonneg : 0 ≤ B.bpx := by
  have hu := B.upper_positive
  have h₁ := B.q₁_nonneg
  unfold bpx
  positivity

theorem bxx_nonneg : 0 ≤ B.bxx := by
  have h₂ := B.q₂_nonneg
  unfold bxx
  positivity

end NormalBounds

namespace NormalData

open Angular (Space)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem dual_bound {w : Space} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v : Space, ‖v‖ = 1 → |⟪w,v⟫| ≤ b) : ‖w‖ ≤ b := by
  rw [← innerSL_apply_norm (𝕜 := ℝ)]
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hb h

private theorem quotient {x y a b : ℝ} (hx : |x| ≤ a) (hy : b ≤ y) (hb : 0 < b) :
    |x/y| ≤ a/b := by
  rw [abs_div,abs_of_pos (hb.trans_le hy)]
  exact div_le_div₀ ((abs_nonneg _).trans hx) hx hb hy

private theorem product {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b :=
  (abs_mul _ _).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

private theorem form_le {A : Mat} {a : ℝ} (ha : ‖A‖ ≤ a) (u v : Space) :
    |bilinear A u v| ≤ a * ‖u‖ * ‖v‖ :=
  (bilinear_le _ _ _).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (norm_nonneg v)) (norm_nonneg u)).trans_eq (by ring))

variable {B : NormalBounds} (D : NormalData B) (σ : Sign)
    {t : ℝ} (ht : t ∈ Icc 0 B.L) (x : Space) {p : Space} (hp : p ≠ 0)

include ht hp

theorem Hp_bound : ‖D.Hp σ t x p‖ ≤ B.upper / √B.lower := by
  have hl := B.lower_positive
  have hu := B.upper_positive
  have hn := norm_pos_iff.mpr hp
  refine dual_bound (by positivity) fun v hv => ?_
  rw [D.Hp_inner σ ht x hp v,abs_mul,sign_abs,one_mul]
  have hh := form_le (D.Q_norm ht x) v p
  rw [hv,mul_one] at hh
  exact (quotient hh (D.rho_lower ht x p) (by positivity)).trans_eq
    (mul_div_mul_right _ _ hn.ne')

theorem Hx_bound : ‖D.Hx σ t x p‖ ≤ B.κ * ‖p‖ := by
  have hl := B.lower_positive
  have hn := norm_pos_iff.mpr hp
  refine dual_bound (mul_nonneg B.κ_nonneg hn.le) fun v hv => ?_
  rw [D.Hx_inner σ ht x hp v,abs_mul,sign_abs,one_mul]
  have hh := form_le (Estimate.unit (D.Q_first_bound ht x) hv) p p
  refine (quotient hh (mul_le_mul_of_nonneg_left (D.rho_lower ht x p)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
  unfold NormalBounds.κ
  field_simp

theorem Hpp_bound : ‖D.Hpp σ t x p‖ ≤ B.bpp / ‖p‖ := by
  have hl := B.lower_positive
  have hn := norm_pos_iff.mpr hp
  have hr := D.rho_lower ht x p
  have hk := div_nonneg B.bpp_pos.le hn.le
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hk fun u hu =>
    dual_bound hk fun v hv => ?_
  rw [D.Hpp_inner σ ht x hp u v,abs_mul,sign_abs,one_mul]
  have h₁ := form_le (D.Q_norm ht x) v u
  have h₂ := product (form_le (D.Q_norm ht x) v p) (form_le (D.Q_norm ht x) u p)
  rw [hv,hu,mul_one,mul_one] at h₁
  rw [hv,hu,mul_one] at h₂
  refine (abs_sub _ _).trans ((add_le_add (quotient h₁ hr (by positivity))
    (quotient h₂ (pow_le_pow_left₀ (by positivity) hr 3) (by positivity))).trans_eq ?_)
  unfold NormalBounds.bpp
  field_simp

theorem Hpx_bound : ‖D.Hpx σ t x p‖ ≤ B.bpx := by
  have hl := B.lower_positive
  have hn := norm_pos_iff.mpr hp
  have hr := D.rho_lower ht x p
  refine ContinuousLinearMap.opNorm_le_of_unit_norm B.bpx_nonneg fun u hu =>
    dual_bound B.bpx_nonneg fun v hv => ?_
  rw [D.Hpx_inner σ ht x hp u v,abs_mul,sign_abs,one_mul]
  have hd := Estimate.unit (D.Q_first_bound ht x) hu
  have h₁ := form_le hd v p
  have h₂ := product (form_le (D.Q_norm ht x) v p) (form_le hd p p)
  rw [hv,mul_one] at h₁ h₂
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3)
    (by norm_num : (0:ℝ) ≤ 2)
  refine (abs_sub _ _).trans ((add_le_add (quotient h₁ hr (by positivity))
    (quotient h₂ hc (by positivity))).trans_eq ?_)
  unfold NormalBounds.bpx
  field_simp

theorem Hxp_bound : ‖D.Hxp σ t x p‖ ≤ B.bpx := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm B.bpx_nonneg fun v hv =>
    dual_bound B.bpx_nonneg fun u hu => ?_
  rw [D.Hxp_transpose σ ht x hp u v]
  exact (abs_real_inner_le_norm _ _).trans ((congrArg (_ * ·) hv).trans_le
    ((mul_one _).trans_le (Estimate.unit (D.Hpx_bound σ ht x hp) hu)))

theorem Hxx_bound : ‖D.Hxx σ t x p‖ ≤ B.bxx * ‖p‖ := by
  have hl := B.lower_positive
  have hn := norm_pos_iff.mpr hp
  have hr := D.rho_lower ht x p
  have hk := mul_nonneg B.bxx_nonneg hn.le
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hk fun u hu =>
    dual_bound hk fun v hv => ?_
  rw [D.Hxx_inner σ ht x hp u v,abs_mul,sign_abs,one_mul]
  have h₁ := form_le (Estimate.unit (Estimate.unit (D.Q_second_bound ht x) hu) hv) p p
  have h₂ := product (form_le (Estimate.unit (D.Q_first_bound ht x) hv) p p)
    (form_le (Estimate.unit (D.Q_first_bound ht x) hu) p p)
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3)
    (by norm_num : (0:ℝ) ≤ 4)
  refine (abs_sub _ _).trans ((add_le_add (quotient h₁
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
    (quotient h₂ hc (by positivity))).trans_eq ?_)
  unfold NormalBounds.bxx
  field_simp

end NormalData
end Curvature.Optical
