import Curvature.Optical.Massive.Slice.Recovery
import Curvature.Optical.Massive.Slice.Morrey.Weak
import Curvature.Optical.Massive.Hessian

/-!
# The equation and low-order estimates for the actual inverse

Use the order zero model for the solution and the half-order model
for the differentiated source. Both use chart distributions, so
the Hessian identity applies to these representatives directly.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sharp (X Cutoff)
open Sobolev (Hs Gradient HasWeakGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open Initial.PlanarMultipliers
open Initial.ForcedStrip.Norms (Horizontal Represents testProduct testProduct_apply)
open Initial.ForcedStrip.Measurable (testMap)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Sobolev (L2Class)
open Graph (Models Shifted)
open Graph (physical_as physical_ae)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η} {d : ℂ}

abbrev list (u : L2Class 2 W) : L1Loc 2 ℂ W :=
  L1Loc.ofFunction ℂ ((Lp.memLp u).locallyIntegrable (by norm_num))

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem list_ae (u : L2Class 2 W) : (list u).repr =ᵐ[volume] u :=
  L1Loc.repr_ofFunction ℂ _

structure Data (D : Block W) (P : Small C₀ h η) (C : ℝ) (d : ℂ)
    (F : Hs 1 2 W) (G : L2Class 2 (Gradient 2 W)) (r : Hs (-(1/2)) 2 (Gradient 2 W))
    (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  first : ‖F‖ ≤ 2*M
  gradient : ‖G‖ ≤ 4*C*M
  source : ‖r‖ ≤ 2*C*M
  weak : Morrey.GradientEq D P.toPlane F G
  equation : Equation D.extra P d (list G) r (Hessian.C D) F

theorem data (N : Models D P C) (hD : D.Clifford) (hC : 1 ≤ C) (S : Shifted D P 0 1 d)
    (f : Hs (1/2) 2 W) :
    let F := S.e.symm (Hs.lower half.1.le f)
    Data D P C d F (Hs.physical le_rfl (N.gradient.out F)) (N.halfGradient.out f) ‖f‖ := by
  let F := S.e.symm (Hs.lower half.1.le f)
  let G := Hs.physical le_rfl (N.gradient.out F)
  have hF : ‖F‖ ≤ 2 * ‖f‖ :=
    (S.e.symm.toContinuousLinearMap.le_of_opNorm_le S.inverse _).trans
      (mul_le_mul_of_nonneg_left (Hs.norm_lower_le half.1.le f) (by norm_num))
  have hg : Morrey.GradientEq D P.toPlane F G := by
    intro φ i
    change (L1Loc.injection (Graph.physical le_rfl (N.gradient.out F))).val φ i = _
    rw [physical_as,N.gradient.out_test]
  refine ⟨norm_nonneg _,hF,?_,N.halfGradient.out_le f,hg,?_⟩
  · have hc : 0 ≤ 2*C := by linarith
    exact (Hs.physical_norm_le _ _).trans ((N.gradient.out_le F).trans
      ((mul_le_mul_of_nonneg_left hF hc).trans_eq (by ring)))
  have he : D.weakExpr P.toPlane (Graph.physical zero_le_one F) +
      d • L1Loc.injection (Graph.physical zero_le_one F) =
      L1Loc.injection (Graph.physical half.1.le f) := by
    rw [physical_as,physical_as,← S.equation]
    dsimp only [F]
    rw [ContinuousLinearEquiv.apply_symm_apply,Graph.lower_distribution]
  have hr : Hessian.grad P.toPlane D (L1Loc.injection (Graph.physical half.1.le f)) =
      complexInjection (-(1/2)) (N.halfGradient.out f) := by
    refine Subtype.ext (funext fun φ => PiLp.ext fun i => ?_)
    rw [Hessian.grad_apply,Hessian.component_ordinary,N.halfGradient.out_test]
  have hs := Hessian.represented P.toPlane hD d (Graph.physical zero_le_one F)
    (Graph.physical half.1.le f) (list G) he (fun i φ => (hg φ i).symm)
  rw [hr,physical_as] at hs
  exact hs

end Curvature.Optical.Massive.Slice
