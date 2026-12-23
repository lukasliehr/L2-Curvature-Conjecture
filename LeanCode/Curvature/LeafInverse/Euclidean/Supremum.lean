import Curvature.LeafInverse.Euclidean.Potential
import Curvature.Sobolev.Morrey

/-!
# Interpolation of the supremum

For `st:a25-leaf-inverse:sobolev`. The Hölder bound of exponent `1/2` compares a value with the
average over a ball of radius `R`. This gives `|V(x)| ≤ C (R^(-1/2) ‖V‖₆ + R^(1/2) ‖DV‖₆)` for every
`R > 0`, and `R = ‖V‖₆ / (‖V‖₆ + ‖DV‖₆)` gives the product form.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.LeafInverse
open Elliptic.CZ Elliptic.Flat
open Sobolev (HasWeakGradient)
open Sobolev.Morrey (unitVolume unitVolume_pos holderConstant holderConstant_nonneg exponent
  ball_volume whole)

/-- The factor of the supremum bound. -/
def supCost : ℝ := unitVolume 3 ^ (-(1/6) : ℝ) + holderConstant 3 6

theorem supCost_nonneg : 0 ≤ supCost :=
  add_nonneg (Real.rpow_nonneg (unitVolume_pos 3).le _)
    (holderConstant_nonneg (by norm_num : ((3:ℕ):ℝ) < 6))

/-- Comparison of a value with the average over a ball. -/
theorem ball_sup {v : X → ℝ} {K a R : ℝ} (x : X) (hR : 0 < R) (ha : 0 ≤ a)
    (hv : eLpNorm v 6 volume ≤ ENNReal.ofReal a) (h : ∀ y ∈ ball x R, |v x - v y| ≤ K) :
    |v x| ≤ unitVolume 3 ^ (-(1/6) : ℝ) * (√R)⁻¹ * a + K := by
  have hu := unitVolume_pos 3
  by_cases hm : |v x| ≤ K
  · exact hm.trans (le_add_of_nonneg_left (by positivity))
  have hp : 0 < |v x| - K := sub_pos.mpr (not_le.mp hm)
  have hb : eLpNorm (fun _ : X => |v x| - K) 6 (volume.restrict (ball x R)) ≤
      ENNReal.ofReal a := by
    refine le_trans ?_ ((eLpNorm_mono_measure v
      (Measure.restrict_le_self (s := ball x R))).trans hv)
    refine eLpNorm_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun y hy => ?_)
    rw [Real.norm_of_nonneg hp.le,Real.norm_eq_abs]
    have h₁ := h y hy
    have h₂ := abs_sub_abs_le_abs_sub (v x) (v y)
    linarith
  have hV : 0 < unitVolume 3 * R^3 := by positivity
  rw [eLpNorm_const _ (by norm_num) (by
      rw [ne_eq,Measure.restrict_eq_zero]
      exact (measure_ball_pos volume x hR).ne'),Measure.restrict_apply_univ,ball_volume x hR,
    ← ofReal_norm,Real.norm_of_nonneg hp.le,ENNReal.ofReal_rpow_of_pos hV,
    ← ENNReal.ofReal_mul hp.le,ENNReal.ofReal_le_ofReal_iff ha] at hb
  have he : (unitVolume 3 * R^3) ^ (1 / (6:ℝ≥0∞).toReal) = unitVolume 3 ^ (1/6 : ℝ) * √R := by
    rw [ENNReal.toReal_ofNat,Real.mul_rpow hu.le (by positivity),← Real.rpow_natCast R 3,
      ← Real.rpow_mul hR.le,Real.sqrt_eq_rpow]
    norm_num
  rw [he] at hb
  have hc : 0 < unitVolume 3 ^ (1/6 : ℝ) := Real.rpow_pos_of_pos hu _
  have hs : 0 < √R := Real.sqrt_pos.mpr hR
  rw [Real.rpow_neg hu.le]
  have h₁ : |v x| - K ≤ (unitVolume 3 ^ (1/6 : ℝ))⁻¹ * (√R)⁻¹ * a := by
    rw [← mul_inv,le_inv_mul_iff₀ (mul_pos hc hs),mul_comm]
    exact hb
  linarith

/-- The product form of the supremum bound in the whole space. -/
theorem supremum {V : X → ℝ} {G : Field} (h : HasWeakGradient ⊤ V G) (hV : MemLp V 6 volume)
    (hG : MemLp G 6 volume) : eLpNorm V ⊤ volume ≤ ENNReal.ofReal supCost *
      (eLpNorm V 6 volume ^ (1/2 : ℝ) *
        (eLpNorm G 6 volume + eLpNorm V 6 volume) ^ (1/2 : ℝ)) := by
  have h₆ : ENNReal.ofReal 6 = 6 := ENNReal.ofReal_ofNat 6
  obtain ⟨v,hv,he,hb,-⟩ := whole (d := 3) (p := 6) (by norm_num) (h₆.symm ▸ hV) (h₆.symm ▸ hG) h
  rw [h₆] at hb
  set a := (eLpNorm V 6 volume).toReal
  set b := (eLpNorm G 6 volume).toReal
  have ha : eLpNorm V 6 volume = ENNReal.ofReal a := (ENNReal.ofReal_toReal hV.2.ne).symm
  have hb' : eLpNorm G 6 volume = ENNReal.ofReal b := (ENNReal.ofReal_toReal hG.2.ne).symm
  have ha₀ : 0 ≤ a := ENNReal.toReal_nonneg
  have hb₀ : 0 ≤ b := ENNReal.toReal_nonneg
  rcases ha₀.eq_or_lt with hz | hz
  · have h₀ : V =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hV.1 (by norm_num : (6:ℝ≥0∞) ≠ 0)).mp (by
      rw [ha,← hz,ENNReal.ofReal_zero])
    rw [eLpNorm_congr_ae h₀,eLpNorm_zero]
    exact zero_le
  have hH := holderConstant_nonneg (by norm_num : ((3:ℕ):ℝ) < 6)
  have hs : 0 < a + b := by linarith
  have hR : 0 < a / (a+b) := div_pos hz hs
  have hx (x : X) : |v x| ≤ supCost * (√a * √(a+b)) := by
    have h₁ := ball_sup (v := v) (K := holderConstant 3 6 * √(a/(a+b)) * b) x hR ha₀
      ((eLpNorm_congr_ae he).trans ha).le (fun y hy => by
        have h₂ := hb.2 x (mem_univ _) y (mem_univ _)
        rw [hb',← ofReal_norm,← ENNReal.ofReal_mul (by positivity),Real.norm_eq_abs,
          ENNReal.ofReal_le_ofReal_iff (by positivity),
          show exponent 3 6 = 1/2 by norm_num [exponent],← Real.sqrt_eq_rpow] at h₂
        refine h₂.trans ?_
        gcongr
        rw [← dist_eq_norm,dist_comm]
        exact (mem_ball.mp hy).le)
    refine h₁.trans ?_
    have hp := Real.sqrt_pos.mpr hz
    have hq := Real.sqrt_pos.mpr hs
    have e₁ : (√(a/(a+b)))⁻¹ * a = √a * √(a+b) := by
      rw [Real.sqrt_div hz.le,inv_div,div_mul_eq_mul_div,div_eq_iff hp.ne']
      nlinarith [Real.mul_self_sqrt hz.le]
    have e₂ : √(a/(a+b)) * b ≤ √a * √(a+b) := by
      rw [Real.sqrt_div hz.le,div_mul_eq_mul_div,div_le_iff₀ hq,mul_assoc,Real.mul_self_sqrt hs.le]
      exact mul_le_mul_of_nonneg_left (by linarith) hp.le
    calc _ = unitVolume 3 ^ (-(1/6) : ℝ) * ((√(a/(a+b)))⁻¹ * a) +
          holderConstant 3 6 * (√(a/(a+b)) * b) := by ring
      _ ≤ unitVolume 3 ^ (-(1/6) : ℝ) * (√a * √(a+b)) + holderConstant 3 6 * (√a * √(a+b)) :=
        add_le_add (le_of_eq (by rw [e₁])) (mul_le_mul_of_nonneg_left e₂ hH)
      _ = _ := by rw [supCost]; ring
  rw [← eLpNorm_congr_ae he,eLpNorm_exponent_top]
  refine (eLpNormEssSup_le_of_ae_bound (.of_forall hx)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul supCost_nonneg,ENNReal.ofReal_mul (Real.sqrt_nonneg _),ha,hb',
    ← ENNReal.ofReal_add hb₀ ha₀,ENNReal.ofReal_rpow_of_nonneg ha₀ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow,add_comm b a]

end Curvature.LeafInverse
