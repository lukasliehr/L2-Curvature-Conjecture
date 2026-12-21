import Curvature.Analysis.CalderonZygmund.Newton.Weak
import Curvature.Measure.PolarIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fundamental solution in three dimensions

For Proposition 11.17 (`sc:cz:newton`), part (b), integrate first on
each ray. After the volume density cancels, the integrand is an exact
derivative. Each ray has compact test support, also at its initial point.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

open Angular (Sphere σ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem polar_rays {f : X → E} (hf : Integrable f volume) :
    (∫ x, f x) = ∫ w : Sphere, (∫ r in Ioi (0 : ℝ), r ^ 2 • f (r • (w:X))) ∂σ := by
  have hp := measurePreserving_polar_three
  have hi := hp.integrable_comp_of_integrable hf
  have he := integral_map hp.aemeasurable (f := f)
    (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at he
  refine he.trans ((integral_prod_symm _ hi).trans ?_)
  apply integral_congr_ae
  filter_upwards with w
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (by exact .of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_subtype_comap measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

def radialGradient (f : X → E) (x : X) := ∑ i, G i x • D i f x

variable {f : X → E} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem ray_compact (hk : HasCompactSupport f) (w : Sphere) :
    HasCompactSupport (fun t : ℝ => f (t • (w:X))) := by
  obtain ⟨R,_,hb⟩ := hk.isCompact.isBounded.exists_pos_norm_lt
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R)
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hx := hb _ h
  have hw : ‖(w:X)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  rw [norm_smul,hw,mul_one] at hx
  exact ht (mem_closedBall_zero_iff.mpr hx.le)

include hf in
omit [CompleteSpace E] in
theorem ray_evaluation (w : Sphere) {r : ℝ} (hr : 0 < r) :
    r^2 • radialGradient f (r • (w:X)) =
      (4*π)⁻¹ • deriv (fun t : ℝ => f (t • (w:X))) r := by
  have hw : ‖(w:X)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have hd : HasDerivAt (fun t : ℝ => t • (w:X)) (w:X) r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const (w:X)
  have he := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd).deriv
  change _ = (4*π)⁻¹ • deriv (f ∘ fun t : ℝ => t • (w:X)) r
  rw [he]
  have hs := congrArg (fderiv ℝ f (r • (w:X))) (Sobolev.sum_coord_axis (w:X))
  rw [← hs,map_sum,Finset.smul_sum,radialGradient,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_smul,smul_smul,D]
  congr 1
  simp only [G,norm_smul,hw,Real.norm_of_nonneg hr.le,mul_one,PiLp.smul_apply,smul_eq_mul]
  field_simp

include hf hk

theorem radial_integral : (∫ x, radialGradient f x) = -f 0 := by
  have hi : Integrable (radialGradient f) :=
    integrable_finsetSum _ fun i _ => (G_local i).integrable_smul_right_of_hasCompactSupport
      (D_smooth i hf).continuous (D_support i hk)
  rw [polar_rays hi]
  have he (w : Sphere) :
      (∫ r in Ioi (0:ℝ), r^2 • radialGradient f (r • (w:X))) = (4*π)⁻¹ • (-f 0) := by
    have hc : ContDiff ℝ 1 (fun t : ℝ => f (t • (w:X))) :=
      (hf.of_le (by simp)).comp (contDiff_id.smul contDiff_const)
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hr => ray_evaluation hf w hr),
      integral_smul,(ray_compact hk w).integral_Ioi_deriv_eq hc,zero_smul]
  simp_rw [he]
  rw [integral_const,Angular.sphere_mass,smul_inv_smul₀ (by positivity)]

theorem fundamental :
    (∫ x, N x • laplacian f x) = -(∫ x, radialGradient f x) ∧
    (∫ x, N x • laplacian f x) = f 0 := by
  have he : (∫ x, N x • laplacian f x) = -∫ x, radialGradient f x := by
    simp only [laplacian,Finset.smul_sum,radialGradient]
    rw [integral_finsetSum _ (fun i _ =>
      N_local.integrable_smul_right_of_hasCompactSupport
        (D_smooth i (D_smooth i hf)).continuous (D_support i (D_support i hk))),
      integral_finsetSum _ (fun i _ => (G_local i).integrable_smul_right_of_hasCompactSupport
        (D_smooth i hf).continuous (D_support i hk)),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => weak_equation i (D_smooth i hf) (D_support i hk)
  exact ⟨he,by rw [he,radial_integral hf hk,neg_neg]⟩

end Curvature.Elliptic.CZ
