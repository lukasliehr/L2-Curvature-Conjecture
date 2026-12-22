import Curvature.Initial.PlanarMultipliers

/-!
# Classical jets on the horizontal Sobolev scale

For `st:fd069-2:branch-energy` use the same distributions at all
orders. A smooth classical jet represents the Fourier derivative
even if its order is negative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.BranchProducts
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open PlanarMultipliers (Field Core Second secondCost)
open Horizontal.FourierDerivative (part derivative)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


variable {f : Field} {s : ℝ} {u : Horizontal s}

theorem part_smooth (i : Fin 2) (sf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (part i f) :=
  (sf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem derivative_rep (i : Fin 2) (hf : Represents f u) (sf : ContDiff ℝ ∞ f) :
    Represents (part i f) (derivative s i u) := by
  refine ⟨(part_smooth i sf).continuous.locallyIntegrable,Subtype.ext (funext fun φ => ?_)⟩
  rw [Horizontal.FourierDerivative.distribution,complexInjection_apply,hf.action,
    L1Loc.injection_ofFunction]
  have hφ : HasCompactSupport (part i (⇑φ)) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun D : Plane →L[ℝ] ℂ => D (axis i))
      (by simp)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := ⇑φ) (g := f) (v := axis i)
    (((part_smooth i φ.contDiff).continuous.mul sf.continuous).integrable_of_hasCompactSupport
      hφ.mul_right)
    ((φ.contDiff.continuous.mul (part_smooth i sf).continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right)
    ((φ.contDiff.continuous.mul sf.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right)
    (fun x _ => φ.contDiff.differentiable (by simp) x)
    (fun x _ => sf.differentiable (by simp) x)
  rw [show ⇑(Sobolev.testD [axis i] φ) = part i (⇑φ) from
    (Sobolev.directional_testD φ [axis i]).symm]
  exact he.symm

theorem derivative_at (i : Fin 2) (hf : Represents f u) (sf : ContDiff ℝ ∞ f)
    {t b : ℝ} (ht : t ≤ s) (hb : t-1 = b) :
    ∃ z : Horizontal b, Represents (part i f) z ∧ ‖z‖ ≤ ‖Hs.lower ht u‖ := by
  subst b
  refine ⟨_,derivative_rep i (hf.lower ht) sf,?_⟩
  exact ((derivative t i).le_of_opNorm_le (Horizontal.FourierDerivative.norm_le _ _) _).trans_eq
    (one_mul _)

end Curvature.Initial.BranchProducts
