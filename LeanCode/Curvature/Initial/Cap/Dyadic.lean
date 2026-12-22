import Curvature.Initial.Cap.Ordered

/-!
# One envelope on all physical shells

Lemma 72.17, `st:a16-optical-cap:metric`. Take the original
envelope with index j+3. This choice is independent of derivative
order and its square sum is exactly η²/4, also at size zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Cap
open Extension.Classical (Choices Setup X radius envelope shellA)
open Extension.Classical.Final (radius_pos dyadic_factor envelope_sum_sq)
open Annulus (CutoffInput Parameters)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

def E (j : ℕ) := envelope D.d.η.toReal (j+3)

theorem E_nonneg (j : ℕ) : 0 ≤ E D j := by unfold E envelope radius; positivity

theorem E_eq (j : ℕ) : E D j = D.d.η.toReal / √(8*radius j) := by
  have he : radius (j+3) = 8*radius j := by unfold radius; rw [pow_add]; ring
  rw [E,envelope,he,neg_div,Real.rpow_neg (by have := radius_pos j; positivity),
    ← Real.sqrt_eq_rpow,div_eq_mul_inv]

theorem E_sum : HasSum (fun j => E D j ^ 2) (D.d.η.toReal ^ 2 / 4) :=
  envelope_sum_sq _

theorem E_bound : (∑' j, E D j ^ 2) ≤ p.W.C * D.d.η.toReal ^ 2 :=
  (p.W.dyadic D.strict).1

def decayCost (p : Parameters S) (m : ℕ) := √(m.factorial:ℝ) * p.W.Cm m

theorem decayCost_nonneg (p : Parameters S) (m : ℕ) : 0 ≤ decayCost p m :=
  mul_nonneg (Real.sqrt_nonneg _) (p.W.annular_pos _).le

theorem scaled_ordered {R : ℝ} (hR : 1 ≤ R) {l m : ℕ} (hl : l ≤ m)
    {x : X} (hx : R ≤ ‖x‖) (hx' : ‖x‖ ≤ 2*R) :
    R^l * (‖ordered l (fun y => D.h y - 1) x‖ + R*‖ordered l D.l x‖) ≤
      decayCost p m * D.d.η.toReal / (4*R) := by
  let y := R⁻¹ • x
  have hr := zero_lt_one.trans_le hR
  have hy : y ∈ shellA := by
    have hh : ‖y‖ = ‖x‖ / R := by
      rw [show y = R⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
        div_eq_inv_mul]
    change 1/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 4
    rw [hh,le_div_iff₀ hr,div_le_iff₀ hr]
    constructor <;> linarith
  have he : R • y = x := smul_inv_smul₀ hr.ne' x
  have hs : ContDiff ℝ ∞ (fun z : X => R • z) := contDiff_id.const_smul _
  have hu := D.physical_smooth.1.sub (contDiff_const (c := (1:Extension.Classical.Matrix3)))
  have ha := add_le_add (ordered_bound (hu.comp hs) hy hl)
    (ordered_bound ((D.physical_smooth.2.comp hs).const_smul R) hy hl)
  rw [← mul_add] at ha
  have hb := ha.trans (mul_le_mul_right (scaled D m hR) _)
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hb
  have hc := (ENNReal.ofReal_le_ofReal_iff (by
    have := p.W.annular_pos m
    positivity)).mp hb
  change ‖ordered l (fun z => D.h (R • z) - 1) y‖ +
      ‖ordered l (fun z => R • D.l (R • z)) y‖ ≤ _ at hc
  rw [ordered_rescale hu hr,ordered_rescale_smul D.physical_smooth.2 hr,he] at hc
  convert hc using 1
  · rw [mul_add,← mul_assoc,pow_succ]
  · unfold decayCost
    ring

private theorem scale_cost {R A η : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (he : 0 ≤ η) (l : ℕ) :
    A * η / (4*R) ≤ R^l * (A * R^(-1/2-(l:ℝ)) * (η / √(8*R))) := by
  have h₀ : R^l * R^(-1/2-(l:ℝ)) = R^(-1/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hR]
    congr 1
    ring
  have h₁ : R^(-1/2:ℝ) * (√(8*R))⁻¹ = (√8 * R)⁻¹ := by
    rw [neg_div,Real.rpow_neg hR.le,← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num),
      ← mul_inv,← mul_assoc,mul_comm (√R) (√8),mul_assoc,Real.mul_self_sqrt hR.le]
  calc
    _ ≤ A * η / (√8 * R) := div_le_div_of_nonneg_left (mul_nonneg hA he)
      (by positivity) (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) hR.le)
    _ = _ := by
      rw [div_eq_mul_inv,← h₁,← h₀,div_eq_mul_inv]
      ring

theorem dyadic (m j : ℕ) {x : X} (hx : radius j ≤ ‖x‖) (hx' : ‖x‖ ≤ 2*radius j)
    (l : ℕ) (hl : l ≤ m) :
    ‖ordered l (fun y => D.h y - 1) x‖ + radius j * ‖ordered l D.l x‖ ≤
      decayCost p m * radius j ^ (-1/2-(l:ℝ)) * E D j := by
  have hr : 1 ≤ radius j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [E_eq]
  exact le_of_mul_le_mul_left ((scaled_ordered D hr hl hx hx').trans
    (scale_cost (radius_pos j) (decayCost_nonneg p m) ENNReal.toReal_nonneg l))
    (pow_pos (radius_pos j) _)

end Curvature.Initial.Cap
