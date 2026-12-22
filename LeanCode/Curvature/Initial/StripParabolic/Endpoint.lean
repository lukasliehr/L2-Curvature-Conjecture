import Curvature.Initial.StripParabolic.Slice

/-!
# Compact tests for the two endpoint terms

The volume density is already part of the coefficients, so the
test action is over horizontal Lebesgue measure. Differentiating
a test on the flux costs exactly one derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


namespace Slice
variable {M δ P Q : ℝ} {S : Slice} (B : S.Bounds M δ)
    {p q : Scalar} (hp : Controlled (1/2) P p) (sp : ContDiff ℝ ∞ p)

include B hp sp

theorem integration_by_parts (φ : Core) :
    (∫ y, φ y * S.divergence p y) =
      -∑ i, ∑ j, ∫ y, part j p y * (S.J i j y * part i (⇑φ) y) := by
  have he (i : Fin 2) : Controlled (-1/2) (2*(M*δ*P)) (S.flux p i) := by
    have hh : Controlled ((-3/2)+2) P p := by
      rw [show (-3/2:ℝ)+2 = 1/2 by ring]
      exact hp
    have hx := B.flux (b := -3/2) (by norm_num) hh sp i
    rwa [show (-3/2:ℝ)+1 = -1/2 by ring] at hx
  have hs (i : Fin 2) : ContDiff ℝ ∞ (S.flux p i) := by
    rw [Slice.flux,Fin.sum_univ_two]
    exact ((B.regular i 0).mul (BranchProducts.part_smooth 0 sp)).add
      ((B.regular i 1).mul (BranchProducts.part_smooth 1 sp))
  have hi (i : Fin 2) : Integrable (fun y => φ y * part i (S.flux p i) y) :=
    (φ.contDiff.continuous.mul (BranchProducts.part_smooth i (hs i)).continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  simp only [divergence,Finset.sum_apply,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨v,hv,_⟩ := he i
  have hd := BranchProducts.derivative_rep i hv (hs i)
  rw [← hd.action,← complexInjection_apply,Horizontal.FourierDerivative.distribution,
    complexInjection_apply,hv.action]
  apply congrArg Neg.neg
  have ht : ⇑(Sobolev.testD [axis i] φ) = part i (⇑φ) :=
    (Sobolev.directional_testD φ [axis i]).symm
  have hk (j : Fin 2) : Integrable (fun y => part j p y * (S.J i j y * part i (⇑φ) y)) := by
    have hh := ((BranchProducts.part_smooth j sp).continuous.mul
      ((B.regular i j).continuous.mul (BranchProducts.part_smooth i φ.contDiff).continuous))
    exact hh.integrable_of_hasCompactSupport
      (show HasCompactSupport (part i (⇑φ)) from ht ▸ (Sobolev.testD [axis i] φ).hasCompactSupport).mul_left.mul_left
  rw [← integral_finsetSum _ (fun j _ => hk j)]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [ht,flux,Finset.sum_apply,Finset.mul_sum,Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pair_bounds (hq : Controlled (-3/2) Q q) (φ : Core) :
    ‖∫ y, φ y * (S.error y * q y)‖ ≤ M*δ*Q * ‖testMap (3/2) φ‖ ∧
    ‖∑ i, ∑ j, ∫ y, part j p y * (S.J i j y * part i (⇑φ) y)‖ ≤
      4*M*δ*P * ‖testMap (3/2) φ‖ := by
  have he := S.endpoint B hp hq sp φ
  rw [integration_by_parts B hp sp,norm_neg] at he
  exact he

end Slice

end Curvature.Initial.StripParabolic
