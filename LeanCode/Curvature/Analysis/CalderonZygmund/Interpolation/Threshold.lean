import Curvature.Analysis.CalderonZygmund.Interpolation.Layer

/-!
# Weighted superlevel estimate for a linear operator on L²

Lemma 11.19 (`st:cz-a:interpolation`). At each threshold split
the input class using two complementary Borel indicators. The two
output classes are compared only at that fixed threshold.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Elliptic.CZ
namespace Interpolation

def Estimate (T : L2 →L[ℂ] L2) (p A : ℝ) :=
  ∀ f : L2, eLpNorm (T f) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume

variable {p r A t : ℝ} {S : Set (ℝ × X)} {T : L2 →L[ℂ] L2}

theorem weighted_coef (p r : ℝ) (hr : 0 < r) (ht : 0 < t) (ha : 0 ≤ A) :
    ENNReal.ofReal (t ^ (p-1)) *
      (ENNReal.ofReal ((t/2) ^ (-r)) * (ENNReal.ofReal A ^ r)) =
      ENNReal.ofReal ((2*A) ^ r) * ENNReal.ofReal (t ^ (p-r-1)) := by
  have he : t ^ (p-1) * ((t/2) ^ (-r) * A ^ r) = (2*A) ^ r * t ^ (p-r-1) := by
    rw [Real.div_rpow ht.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul,Real.mul_rpow (by norm_num) ha,
      show p-r-1 = p-1 + (-r) by ring,Real.rpow_add ht]
    ring
  rw [ENNReal.ofReal_rpow_of_nonneg ha hr.le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),he]

theorem layer_eq (f : X → ℂ) (S : Set (ℝ × X)) (t : ℝ) (p : ℝ) (hr : 0 < r) :
    layer p r f S t = ENNReal.ofReal (t ^ (p-r-1)) *
      ∫⁻ x, ‖((Prod.mk t ⁻¹' S).indicator f) x‖ₑ ^ r := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  by_cases hx : (t,x) ∈ S <;> simp [piece,indicator,hx,ENNReal.zero_rpow_of_pos hr]

theorem weighted_piece (hT : Estimate T r A) (hr : 0 < r) (ha : 0 ≤ A) (ht : 0 < t)
    (f g : L2) (he : ⇑g =ᵐ[volume] (Prod.mk t ⁻¹' S).indicator f) :
    ENNReal.ofReal (t ^ (p-1)) * volume {x | ENNReal.ofReal (t/2) ≤ ‖T g x‖ₑ} ≤
      ENNReal.ofReal ((2*A) ^ r) * layer p r f S t := by
  refine (mul_le_mul_right (threshold_length (Lp.memLp (T g)).1 (half_pos ht) hr) _).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow (hT g) hr.le) _) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,eLpNorm_congr_ae he,norm_power hr,
    ← mul_assoc (ENNReal.ofReal ((t/2) ^ (-r))),← mul_assoc,weighted_coef p r hr ht ha,
    layer_eq _ _ _ _ hr,mul_assoc]

theorem split_level (T : L2 →L[ℂ] L2) (f g h : L2) (he : g + h = f) (t : ℝ) :
    volume {x | t < ‖T f x‖} ≤
      volume {x | ENNReal.ofReal (t/2) ≤ ‖T g x‖ₑ} +
      volume {x | ENNReal.ofReal (t/2) ≤ ‖T h x‖ₑ} := by
  rw [← he,map_add]
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [Lp.coeFn_add (T g) (T h)] with x hx
  intro hx'
  change t < ‖(T g + T h) x‖ at hx'
  rw [hx,Pi.add_apply] at hx'
  change ENNReal.ofReal (t/2) ≤ ‖T g x‖ₑ ∨ ENNReal.ofReal (t/2) ≤ ‖T h x‖ₑ
  rw [← ofReal_norm,← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  by_contra! hlt
  linarith [norm_add_le (T g x) (T h x)]

theorem threshold (h₂ : Estimate T 2 1) (hT : Estimate T r A) (hr : 0 < r) (ha : 0 ≤ A)
    (f : L2) (ht : 0 < t) (p : ℝ) :
    ENNReal.ofReal (t ^ (p-1)) * volume {x | t < ‖T f x‖} ≤
      4 * layer p 2 f (above f) t + ENNReal.ofReal ((2*A)^r) * layer p r f (above f)ᶜ t := by
  have hm := above_measurable (Lp.stronglyMeasurable f).measurable
  have hc : Measurable (Prod.mk t : X → ℝ × X) := measurable_const.prodMk measurable_id
  have hg := (Lp.memLp f).indicator (hm.preimage hc)
  have hh := (Lp.memLp f).indicator (hm.compl.preimage hc)
  let g := hg.toLp _
  let h := hh.toLp _
  have he : g + h = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add g h,hg.coeFn_toLp,hh.coeFn_toLp] with x hx hxg hxh
    change g x = _ at hxg
    change h x = _ at hxh
    rw [hx,Pi.add_apply,hxg,hxh]
    by_cases h : (t,x) ∈ above f <;> simp [indicator,h]
  refine (mul_le_mul_right (split_level T f g h he t) _).trans ?_
  rw [mul_add]
  have hu := weighted_piece (p := p) (S := above f) h₂ (by norm_num) zero_le_one ht f g hg.coeFn_toLp
  norm_num [Real.rpow_two] at hu
  exact add_le_add hu (weighted_piece hT hr ha ht f h hh.coeFn_toLp)

end Interpolation
end Curvature.Elliptic.CZ
