import Curvature.Initial.Transverse.Divergence
import Curvature.Initial.Transverse.Primitive

/-!
# One transverse derivative

Lemma `st:initial-frequency:divergence-identities`. The real vector
field differentiates the squared complex modulus. Only its derivative
of the amplitude is assumed square integrable.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Transverse
open Sobolev (Domain axis)

variable {p : Domain 3 → ℝ} {Z : Domain 3 → Domain 3} {F : ℝ → ℂ} {v : Domain 3 → ℂ}
    {B C D δ : ℝ}

theorem bound_real (hp : ContDiff ℝ 1 p) (hD : ∀ x, ‖fderiv ℝ p x‖ ≤ D)
    (hZ : ContDiff ℝ 1 Z) (hC : ∀ x, ‖Z x‖ ≤ C)
    (hdiv : ∀ x, ∑ i, fderiv ℝ Z x (axis i) i = 0)
    (htrans : ∀ x, δ ≤ fderiv ℝ p x (Z x))
    (hc : Continuous F) (hB : ∀ t, ‖F t‖ ≤ B) (hf : MemLp F 2 volume)
    (hs : ContDiff ℝ 1 v) (hv : MemLp v 2 volume)
    (hw : MemLp (fun x => fderiv ℝ v x (Z x)) 2 volume) :
    δ * lpNorm (fun x => F (p x) * v x) 2 volume ^ 2 ≤
      2 * lpNorm F 2 volume ^ 2 * lpNorm v 2 volume *
      lpNorm (fun x => fderiv ℝ v x (Z x)) 2 volume := by
  let G (x : Domain 3) := fderiv ℝ (flux F p v) x (Z x)
  let w (x : Domain 3) := fderiv ℝ v x (Z x)
  let A := 2 * lpNorm F 2 volume ^ 2
  obtain ⟨hi,hb⟩ := Heat.holder ENNReal.inv_two_add_inv_two hv hw
  have hm := product_memLp hp.continuous hc hB hv
  have hsq := (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  have hG : Integrable G volume := by
    have hg := flux_smooth hc hp hs
    refine ((hsq.const_mul (D*C)).add (hi.const_mul A)).mono'
      (((hg.continuous_fderiv one_ne_zero).clm_apply hZ.continuous).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    change ‖fderiv ℝ (flux F p v) x (Z x)‖ ≤ D*C * ‖F (p x) * v x‖ ^ 2 +
      A * (‖v x‖ * ‖w x‖)
    rw [flux_deriv hc hp hs]
    refine (norm_add_le ..).trans (add_le_add ?_ (flux_error hf _ _ _))
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_right (((fderiv ℝ p x).le_opNorm _).trans ?_) (sq_nonneg _)
    exact mul_le_mul (hD x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hD 0))
  have he : (∫ x, G x) = 0 := integral_directional hZ hC hdiv (flux_smooth hc hp hs)
    (flux_integrable hc hf hp.continuous hv) hG
  have hle (x : Domain 3) : δ * ‖F (p x) * v x‖ ^ 2 ≤ G x + A * (‖v x‖ * ‖w x‖) := by
    have h := flux_error hf (p x) (v x) (w x)
    rw [Real.norm_eq_abs] at h
    unfold G A w
    rw [flux_deriv hc hp hs]
    unfold w at h
    linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_right (htrans x)
      (sq_nonneg ‖F (p x) * v x‖)]
  have h := integral_mono (hsq.const_mul δ) (hG.add (hi.const_mul A)) hle
  rw [integral_add' hG (hi.const_mul A),he,zero_add,integral_const_mul,
    integral_const_mul,← Sobolev.eLpNorm_two_sq hm,toReal_eLpNorm hm.1] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hb (show 0 ≤ A by unfold A; positivity)).trans_eq
    (mul_assoc _ _ _).symm)

theorem bound (hp : ContDiff ℝ 1 p) (hD : ∀ x, ‖fderiv ℝ p x‖ ≤ D)
    (hZ : ContDiff ℝ 1 Z) (hC : ∀ x, ‖Z x‖ ≤ C)
    (hdiv : ∀ x, ∑ i, fderiv ℝ Z x (axis i) i = 0) (hδ : 0 < δ)
    (htrans : ∀ x, δ ≤ fderiv ℝ p x (Z x))
    (hc : Continuous F) (hB : ∀ t, ‖F t‖ ≤ B) (hf : MemLp F 2 volume)
    (hs : ContDiff ℝ 1 v) (hv : MemLp v 2 volume)
    (hw : MemLp (fun x => fderiv ℝ v x (Z x)) 2 volume) :
    ENNReal.ofReal δ * eLpNorm (fun x => F (p x) * v x) 2 volume ^ 2 ≤
      2 * eLpNorm F 2 volume ^ 2 * eLpNorm v 2 volume *
      eLpNorm (fun x => fderiv ℝ v x (Z x)) 2 volume := by
  have hm := product_memLp hp.continuous hc hB hv
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top hm.2.ne)) (by
      have := hf.2
      have := hv.2
      have := hw.2
      finiteness)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_ofNat,toReal_eLpNorm hm.1,toReal_eLpNorm hf.1,toReal_eLpNorm hv.1,
    toReal_eLpNorm hw.1]
  exact bound_real hp hD hZ hC hdiv htrans hc hB hf hs hv hw

end Curvature.Initial.Transverse
