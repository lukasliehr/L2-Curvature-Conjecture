import Curvature.Sharp.Sobolev.Low
import Curvature.Sharp.Sobolev.Layers
import Curvature.Elliptic.CZBackground.Measure

/-!
# Frequency splitting at an arbitrary level

First estimate the distribution function numerically at each
positive threshold. A strictly positive comparison bound for
the homogeneous norm is used here, allowing the same argument
to apply when that norm is zero.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


private theorem normalized_tail (ht : 0 < t) (p : ℝ) :
    ENNReal.ofReal (t^(p-1)) * ENNReal.ofReal ((t/2)^(-(2:ℝ))) =
      4 * ENNReal.ofReal (t^(p-2-1)) := by
  have he : t^(p-1) * (t/2)^(-(2:ℝ)) = 4 * t^(p-2-1) := by
    rw [show p-2-1 = p-1 + -(2:ℝ) by ring,Real.rpow_add ht,
      Real.div_rpow ht.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_two (2:ℝ),div_inv_eq_mul]
    ring
  rw [← ENNReal.ofReal_mul (by positivity),he,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_ofNat]

theorem threshold_length (f g : L2Class 2 E) (ht : 0 < t) (hg : ∀ᵐ x, ‖g x‖ ≤ t/2)
    (s : ℝ) :
    ENNReal.ofReal (t^(p s-1)) * volume {x | t < ‖f x‖} ≤
      4 * ENNReal.ofReal (t^(p s-2-1)) * eLpNorm ⇑(f-g) 2 volume ^ 2 := by
  have hm : volume {x | t < ‖f x‖} ≤
      volume {x | ENNReal.ofReal (t/2) ≤ ‖(f-g) x‖ₑ} := by
    apply measure_mono_ae
    filter_upwards [hg,Lp.coeFn_sub f g] with x hx he
    intro ht'
    change t < ‖f x‖ at ht'
    change ENNReal.ofReal (t/2) ≤ ‖(f-g) x‖ₑ
    rw [he,Pi.sub_apply,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by linarith [norm_sub_norm_le (f x) (g x)])
  have h := Elliptic.CZ.threshold_length (Lp.memLp (f-g)).1 (half_pos ht)
    (by norm_num : (0:ℝ) < 2)
  rw [ENNReal.ofReal_ofNat,ENNReal.rpow_two] at h
  refine (mul_le_mul_right (hm.trans h) _).trans_eq ?_
  rw [← mul_assoc,normalized_tail ht]

theorem layer_tail {b R : ℝ} (hb : 0 < b) (hR : 0 < R) (hs : s ∈ Ioo (0:ℝ) 1)
    (he : b*R^(1-s) = t) (u : X → E) :
    (∫⁻ ξ, layer s b u t ξ) =
      ENNReal.ofReal (t^(p s-2-1)) * eLpNorm ((low R)ᶜ.indicator u) 2 volume ^ 2 := by
  rw [norm_two,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  have hi : t < b * radius ξ ^ (1-s) ↔ ξ ∉ low R := by
    rw [← he,mul_lt_mul_iff_right₀ hb,Real.rpow_lt_rpow_iff hR.le
      (radius_nonneg ξ) (sub_pos.mpr hs.2)]
    exact not_le.symm
  by_cases hx : ξ ∈ low R <;> simp [layer,hi,hx]

variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem split (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 E)
    (hu : MemLp (homogeneousWeight s u) 2) {B : ℝ}
    (hb : eLpNorm (homogeneousWeight s u) 2 volume ≤ ENNReal.ofReal B) (hB : 0 < B)
    (ht : 0 < t) :
    ENNReal.ofReal (t^(p s-1)) * volume {x | t < ‖(𝓕⁻ u : L2Class 2 E) x‖} ≤
      4 * ∫⁻ ξ, layer s (2*D s*B) u t ξ := by
  have hD := D_pos hs
  have hs' := sub_pos.mpr hs.2
  let R := (t/(2*D s*B))^((1-s)⁻¹)
  have hR : 0 < R := by unfold R; positivity
  have he : 2*D s*B*R^(1-s) = t := by
    unfold R
    rw [Real.rpow_inv_rpow (by positivity) hs'.ne',mul_div_cancel₀ _ (by positivity)]
  have he' : D s * R^(1-s) * B = t/2 := by rw [← he]; ring
  have hl := low_inverse hs hR u hu hb hB.le
  dsimp only at hl
  rw [he'] at hl
  refine (threshold_length _ _ ht hl s).trans_eq ?_
  rw [tail_norm,layer_tail (by positivity) hR hs he,mul_assoc]

end Curvature.Sharp.PlaneSobolev
