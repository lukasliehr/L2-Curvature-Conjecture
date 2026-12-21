import Curvature.Heat.Plane.Metric
import Curvature.Wave.CompactPartial

/-!
# Scalar partials of compact complex functions

For `st:heat-a:form-domain`(1), the ordinary integral of each
coordinate derivative is zero. Only the scalar compact support is
required; the two factors giving the scalar need not both be compact.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Heat.Plane
open Sobolev (axis)

theorem compact_partial {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (i : Fin 2) :
    Integrable (fun x => fderiv ℝ f x (axis i)) volume ∧
      (∫ x, fderiv ℝ f x (axis i)) = 0 := by
  have hc : Continuous (fun x => fderiv ℝ f x (axis i)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (hk.fderiv_apply ℝ _)
  have he (L : ℂ →L[ℝ] ℝ) : L (∫ x, fderiv ℝ f x (axis i)) = 0 := by
    rw [← L.integral_comp_comm hi]
    have hd (x : X) := L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    exact (Wave.integral_compact_directional (Sobolev.norm_axis i)
      (hk.comp_left (map_zero L)) (L.continuous.comp hc)
      (fun x => (hd x).hasLineDerivAt (axis i))).2
  exact ⟨hi,Complex.ext (he Complex.reCLM) (he Complex.imCLM)⟩

theorem Comparable.integral {c : ℝ} (P : Comparable c) (f : X → ℂ) :
    (∫ x, f x ∂P.μ) = ∫ x, (P.ρ x : ℂ) * f x := by
  rw [Comparable.μ,integral_withDensity_eq_integral_toReal_smul
    P.density_smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.density_pos _).le,Complex.real_smul]

end Curvature.Heat.Plane
