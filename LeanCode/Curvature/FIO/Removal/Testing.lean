import Curvature.FIO.Cubes.Gram

/-!
# Testing one branch on a compactly supported function

Theorem `sc:fio:actual-inverse`. The spectral input is in the
bounded-frequency subspace. The test only needs a continuous
compactly supported representative for the interchange of integrals.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Sobolev (pairing)

variable (d : Data) (σ : Sign) (N : Scale) (f : D)
    {u : X → ℂ} (hu : Continuous u) (hk : HasCompactSupport u)

include hu hk

theorem test_product :
    Integrable (Function.uncurry (fun x ξ => e (d.Φ σ N x ξ) * f.val ξ * star (u x)))
      (volume.prod volume) := by
  have hm := (((Cubes.e_measurable.comp (d.measurable_Φ σ N)).mul
    ((Lp.stronglyMeasurable f.val).measurable.comp measurable_snd)).mul
    (continuous_star.measurable.comp (hu.measurable.comp measurable_fst)))
  refine ((hu.integrable_of_hasCompactSupport hk).norm.mul_prod
    (Initial.Bounds.integrable f).norm).mono' hm.aestronglyMeasurable (.of_forall fun p => ?_)
  change ‖e (d.Φ σ N p.1 p.2) * f.val p.2 * star (u p.1)‖ ≤ ‖u p.1‖ * ‖f.val p.2‖
  rw [norm_mul,norm_mul,Cubes.e_norm,one_mul,norm_star,mul_comm]

theorem test_pair {v : Scalar} (hv : ⇑v =ᵐ[volume] u) :
    Integrable (fun ξ => d.testIntegral σ N u ξ * f.val ξ) ∧
    pairing ℂ (d.regularized σ N f) v =
      (normalization : ℂ) * ∫ ξ, d.testIntegral σ N u ξ * f.val ξ := by
  have h := d.test_product σ N f hu hk
  have he (ξ : X) : (∫ x, e (d.Φ σ N x ξ) * f.val ξ * star (u x)) =
      d.testIntegral σ N u ξ * f.val ξ := by
    rw [testIntegral,← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => mul_right_comm _ _ _)
  refine ⟨h.integral_prod_right.congr (.of_forall he),?_⟩
  have he' : (∫ ξ, d.testIntegral σ N u ξ * f.val ξ) =
      ∫ x, ∫ ξ, e (d.Φ σ N x ξ) * f.val ξ * star (u x) := by
    rw [integral_integral_swap h]
    exact integral_congr_ae (.of_forall fun ξ => (he ξ).symm)
  rw [pairing_integral,he',← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [d.regularized_ae σ N f,hv] with x hx hvx
  rw [hx,hvx,d.M_apply,integral_mul_const,Complex.real_smul,mul_assoc]

omit hu hk in
theorem test_low (n : ℕ+) (w : X → ℂ) {ξ : X} (hξ : ‖ξ‖ ≤ (n:ℝ)) :
    d.testIntegral σ n w ξ = d.testIntegral σ ⊤ w ξ := by
  simp only [testIntegral,d.Φ_low σ n _ hξ]

end Curvature.FIO.Branch.Data
