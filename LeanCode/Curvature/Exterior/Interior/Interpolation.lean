import Curvature.Exterior.Interior.Interpolation.Holder
import Curvature.Exterior.Interior.Interpolation.Parts

/-!
# Weighted gradient interpolation

For `st:fd094-1:schauder-step` combine the divergence estimate
with local integration by parts and Hölder on the same ball.
Only the solution itself needs an unweighted integrability hypothesis.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Interior

open RadialCutoff (c₀ c₀_ge)
open Interpolation (v A divZ divZ_bound)
variable {r s p K W₀ : ℝ} {u : Space → ℝ}

theorem interpolation (hr : 0 < r) (hrs : r < s) (hp : 2 < p)
    (hu : ContDiffOn ℝ ∞ u (O s)) (hm : MemLp u (ENNReal.ofReal p) (μ s)) :
    Y r s p u ^ 2 ≤ p * U s p u * (c₀ * (s-r)⁻¹ * Y r s p u + X r s p u) := by
  let q := ENNReal.ofReal p
  let D := c₀ * (s-r)⁻¹
  have hd : 0 ≤ D := mul_nonneg (zero_le_one.trans c₀_ge)
    (inv_nonneg.mpr (sub_nonneg.mpr hrs.le))
  have hp' : 0 < p := by linarith
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  have hv : MemLp (v r s u) q (μ s) := (weighted_mem hr hrs hu q).1
  have ha : MemLp (A r s u) q (μ s) := (weighted_mem hr hrs hu q).2
  let b := D • (fun x => ‖v r s u x‖) + fun x => ‖A r s u x‖
  have hb : MemLp b q (μ s) := (hv.norm.const_smul D).add ha.norm
  have hx : lpNorm (A r s u) q (μ s) = X r s p u := (toReal_eLpNorm ha.1).symm
  have hy : lpNorm (v r s u) q (μ s) = Y r s p u := (toReal_eLpNorm hv.1).symm
  have hb' : lpNorm b q (μ s) ≤ D * Y r s p u + X r s p u := by
    refine (lpNorm_add_le (hv.norm.const_smul D) hq).trans_eq ?_
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hd,lpNorm_norm hv.1,
      lpNorm_norm ha.1,hx,hy]
  have he : ∀ᵐ x ∂μ s, ‖divZ r s p u x * u x‖ ≤
      p * (‖u x‖ * b x * ‖v r s u x‖ ^ (p-2)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (O s) from measurableSet_ball)] with x hx'
    rw [norm_mul,Real.norm_eq_abs (divZ _ _ _ _ _)]
    refine (mul_le_mul_of_nonneg_right (divZ_bound hr hrs hu hp hx') (norm_nonneg _)).trans_eq ?_
    change p * b x * ‖v r s u x‖ ^ (p-2) * ‖u x‖ = _
    ring
  have ht := Interpolation.cancel hp hm hb hv he (Interpolation.identity hr hrs hu hp)
  rw [← hy,U,toReal_eLpNorm hm.1]
  rw [← hy] at hb'
  exact ht.trans (mul_le_mul_of_nonneg_left hb' (mul_nonneg hp'.le lpNorm_nonneg))

def absorbConstant (r s p K : ℝ) :=
  let M := 1 + p * (c₀*(s-r)⁻¹ + 2*K)
  K*(1+M) + M

theorem absorbConstant_pos (hrs : r < s) (hp : 2 < p) (hk : 0 ≤ K) :
    0 < absorbConstant r s p K := by
  have := sub_pos.mpr hrs
  have := zero_lt_one.trans_le c₀_ge
  have : 0 < p := by linarith
  unfold absorbConstant
  positivity

private theorem close_gradient {x y w d : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p) (hk : 0 ≤ K)
    (hy : 0 ≤ y) (hw : 0 ≤ w) (hx : x ≤ K * (w+y))
    (h : y^2 ≤ p * w * (d*y+x)) :
    y ≤ (1+p*(d+2*K))*w := by
  rcases le_or_gt y w with hl|hl
  · exact hl.trans (le_mul_of_one_le_left hw (le_add_of_nonneg_right (by positivity)))
  have hb : x ≤ K*(y+y) := hx.trans (mul_le_mul_of_nonneg_left (add_le_add hl.le le_rfl) hk)
  apply le_of_mul_le_mul_right _ (hw.trans_lt hl)
  rw [← sq]
  calc
    _ ≤ p*w*(d*y + K*(y+y)) :=
      h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (mul_nonneg hp hw))
    _ = p*(d+2*K)*w*y := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) hw) hy

/-- Absorb the first derivative in the localized Calderón–Zygmund bound. -/
theorem absorption (hr : 0 < r) (hrs : r < s) (hp : 2 < p)
    (hu : ContDiffOn ℝ ∞ u (O s)) (hm : MemLp u (ENNReal.ofReal p) (μ s))
    (hk : 0 ≤ K) (hw : U s p u ≤ W₀) (hx : X r s p u ≤ K * (W₀ + Y r s p u)) :
    X r s p u + Y r s p u ≤ absorbConstant r s p K * W₀ := by
  have hi := interpolation hr hrs hp hu hm
  have hy : 0 ≤ Y r s p u := ENNReal.toReal_nonneg
  have hx' : 0 ≤ X r s p u := ENNReal.toReal_nonneg
  have hw' : 0 ≤ W₀ := ENNReal.toReal_nonneg.trans hw
  have hd := mul_nonneg (zero_le_one.trans c₀_ge) (inv_nonneg.mpr (sub_nonneg.mpr hrs.le))
  have hp' : 0 ≤ p := by linarith
  have h := close_gradient hd hp' hk hy hw' hx (hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw hp') (by positivity)))
  exact (add_le_add (hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hk)) h).trans_eq
    (by unfold absorbConstant; ring)

end Curvature.Exterior.Interior
