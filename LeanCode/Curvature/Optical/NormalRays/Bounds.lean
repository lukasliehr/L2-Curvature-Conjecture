import Curvature.Optical.NormalRays.Derivatives

/-!
# Operator bounds for the coefficient and its two spatial derivatives

Lemma `st:fd031-1:quadratic-symbol`. Estimate the evaluated
derivatives on unit vectors before taking either operator norm.
The numerical bounds are fixed by the data class.
-/

open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Space)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

namespace Estimate

variable {E : Type*} {a b : ℝ}

theorem mul [NormedRing E] {x y : E} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*y‖ ≤ a*b :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem smul [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℝ} {y : E}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x • y‖ ≤ a*b :=
  (norm_smul x y).trans_le (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem unit [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Space →L[ℝ] E}
    (hT : ‖T‖ ≤ a) {v : Space} (hv : ‖v‖ = 1) : ‖T v‖ ≤ a :=
  (T.le_of_opNorm_le hT v).trans_eq (by rw [hv,mul_one])

end Estimate

variable {B : NormalBounds} (D : NormalData B) {t : ℝ} (ht : t ∈ Icc 0 B.L)
    (x : Space)

local notation "d" => spatialDeriv
local notation "z" => (t,x)

include ht

theorem G_first_bound : ‖d D.G z‖ ≤ B.B₁/B.m^2 := by
  have hm := B.lower_pos
  have h₁ := B.first_nonneg
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hg := D.G_norm ht x
  have hd := Estimate.unit ((le_max_right _ _).trans (D.first t ht x)) hv
  rw [D.G_first ht]
  exact (Estimate.mul (Estimate.mul ((norm_neg _).trans_le hg) hd) hg).trans_eq (by ring)

theorem G_second_bound :
    ‖d (d D.G) z‖ ≤ B.B₂/B.m^2 + 2*B.B₁^2/B.m^3 := by
  have hm := B.lower_pos
  have h₂ := B.second_nonneg
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu =>
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hg := D.G_norm ht x
  have hG := Estimate.unit (D.G_first_bound ht x) hu
  have ha := Estimate.unit ((le_max_right _ _).trans (D.first t ht x)) hv
  have hb := Estimate.unit (Estimate.unit ((le_max_right _ _).trans (D.second t ht x)) hu) hv
  have he := (norm_neg _).trans_le hg
  rw [D.G_second ht]
  refine (norm_add_le_of_le
    (Estimate.mul (norm_add_le_of_le (Estimate.mul ((norm_neg _).trans_le hG) ha)
      (Estimate.mul he hb)) hg) (Estimate.mul (Estimate.mul he ha) hG)).trans_eq ?_
  ring

theorem lapseSq_bound : ‖D.lapseSq z‖ ≤ B.M^2 := by
  rw [lapseSq,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (D.n_pos ht x).le (D.lapse t ht x).2 2

theorem lapseSq_first_bound : ‖d D.lapseSq z‖ ≤ 2*B.M*B.B₁ := by
  have hM := B.M_pos
  have h₁ := B.first_nonneg
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hn := (Real.norm_of_nonneg (D.n_pos ht x).le).trans_le (D.lapse t ht x).2
  rw [D.lapseSq_first ht]
  exact Estimate.mul (Estimate.mul (Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).le hn)
    (Estimate.unit ((le_max_left _ _).trans (D.first t ht x)) hv)

theorem lapseSq_second_bound : ‖d (d D.lapseSq) z‖ ≤ 2*(B.B₁^2+B.M*B.B₂) := by
  have hM := B.M_pos
  have h₂ := B.second_nonneg
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu =>
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hn := (Real.norm_of_nonneg (D.n_pos ht x).le).trans_le (D.lapse t ht x).2
  have ha := (le_max_left _ _).trans (D.first t ht x)
  have hb := Estimate.unit (Estimate.unit ((le_max_left _ _).trans (D.second t ht x)) hu) hv
  rw [D.lapseSq_second ht,sq]
  exact Estimate.mul (Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).le
    (norm_add_le_of_le (Estimate.mul (Estimate.unit ha hu) (Estimate.unit ha hv))
      (Estimate.mul hn hb))

theorem Q_first_bound : ‖d D.Q z‖ ≤ B.q₁ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm B.q₁_nonneg fun v hv => ?_
  rw [D.Q_first ht]
  refine (norm_add_le_of_le
    (Estimate.smul (D.lapseSq_bound ht x) (Estimate.unit (D.G_first_bound ht x) hv))
    (Estimate.smul (Estimate.unit (D.lapseSq_first_bound ht x) hv) (D.G_norm ht x))).trans_eq ?_
  unfold NormalBounds.q₁
  ring

theorem Q_second_bound : ‖d (d D.Q) z‖ ≤ B.q₂ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm B.q₂_nonneg fun u hu =>
    ContinuousLinearMap.opNorm_le_of_unit_norm B.q₂_nonneg fun v hv => ?_
  have hn := D.lapseSq_first_bound ht x
  have hg := D.G_first_bound ht x
  have hn₂ := Estimate.unit (Estimate.unit (D.lapseSq_second_bound ht x) hu) hv
  have hg₂ := Estimate.unit (Estimate.unit (D.G_second_bound ht x) hu) hv
  rw [D.Q_second ht]
  refine (norm_add_le_of_le (norm_add_le_of_le (Estimate.smul (D.lapseSq_bound ht x) hg₂)
    (Estimate.smul (Estimate.unit hn hu) (Estimate.unit hg hv)))
    (norm_add_le_of_le (Estimate.smul (Estimate.unit hn hv) (Estimate.unit hg hu))
      (Estimate.smul hn₂ (D.G_norm ht x)))).trans_eq ?_
  unfold NormalBounds.q₂
  ring

end Curvature.Optical.NormalData
