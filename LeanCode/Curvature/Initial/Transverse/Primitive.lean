import Curvature.Heat.Holder
import Curvature.Sobolev.ThreeSmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The oriented primitive of the squared profile

The signed primitive is bounded on both half-lines by the same
squared L² norm. Its derivative is the pointwise density, also at zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Transverse
open Sobolev (Domain)

def primitive (F : ℝ → ℂ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, ‖F s‖ ^ 2

variable {F : ℝ → ℂ}

theorem primitive_deriv (hc : Continuous F) (t : ℝ) :
    HasDerivAt (primitive F) (‖F t‖ ^ 2) t := by
  have hm := hc.norm.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
    (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt

theorem primitive_smooth (hc : Continuous F) : ContDiff ℝ 1 (primitive F) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (primitive_deriv hc t).differentiableAt,?_⟩
  rw [show deriv (primitive F) = fun t => ‖F t‖ ^ 2 from
    funext fun t => (primitive_deriv hc t).deriv]
  exact hc.norm.pow 2

theorem norm_primitive (hf : MemLp F 2 volume) (t : ℝ) :
    ‖primitive F t‖ ≤ lpNorm F 2 volume ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have he : lpNorm F 2 volume ^ 2 = ∫ s, ‖F s‖ ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.1]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [he,primitive]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)

variable {p : Domain 3 → ℝ} {v : Domain 3 → ℂ} {B : ℝ}

theorem product_memLp (hp : Continuous p) (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ B)
    (hv : MemLp v 2 volume) :
    MemLp (fun x => F (p x) * v x) 2 volume := by
  refine (hv.norm.const_mul B).mono' ((hc.comp hp).aestronglyMeasurable.mul hv.1)
    (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

def flux (F : ℝ → ℂ) (p : Domain 3 → ℝ) (v : Domain 3 → ℂ) (x : Domain 3) : ℝ :=
  primitive F (p x) * ‖v x‖ ^ 2

theorem flux_smooth (hc : Continuous F) (hp : ContDiff ℝ 1 p) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (flux F p v) :=
  ((primitive_smooth hc).comp hp).mul (hv.norm_sq ℝ)

theorem flux_integrable (hc : Continuous F) (hf : MemLp F 2 volume) (hp : Continuous p)
    (hv : MemLp v 2 volume) : Integrable (flux F p v) volume := by
  have hi := (memLp_two_iff_integrable_sq_norm hv.1).mp hv
  refine (hi.const_mul (lpNorm F 2 volume ^ 2)).mono'
    ((((primitive_smooth hc).continuous.comp hp).aestronglyMeasurable).mul hi.1)
    (.of_forall fun x => ?_)
  rw [flux,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (norm_primitive hf _) (sq_nonneg _)

theorem flux_deriv (hc : Continuous F) (hp : ContDiff ℝ 1 p) (hv : ContDiff ℝ 1 v)
    (x z : Domain 3) :
    fderiv ℝ (flux F p v) x z =
      fderiv ℝ p x z * ‖F (p x) * v x‖ ^ 2 +
      2 * primitive F (p x) * ⟪v x, fderiv ℝ v x z⟫ := by
  have ha := (primitive_deriv hc (p x)).comp_hasFDerivAt x
    (hp.differentiable one_ne_zero x).hasFDerivAt
  have hb := (hv.differentiable one_ne_zero x).hasFDerivAt.norm_sq
  change fderiv ℝ (fun y => (primitive F ∘ p) y * ‖v y‖ ^ 2) x z = _
  rw [fderiv_fun_mul ha.differentiableAt hb.differentiableAt,ha.fderiv,hb.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Function.comp_apply,innerSL_apply_apply,norm_mul,two_smul]
  ring

theorem flux_error (hf : MemLp F 2 volume) (t : ℝ) (u w : ℂ) :
    ‖2 * primitive F t * ⟪u,w⟫‖ ≤ 2 * lpNorm F 2 volume ^ 2 * (‖u‖ * ‖w‖) := by
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_primitive hf _) (by norm_num))
    (norm_inner_le_norm (𝕜 := ℝ) _ _) (norm_nonneg _) (by positivity)

end Curvature.Initial.Transverse
