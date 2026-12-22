import Curvature.Optical.Massive.Slice.Vector
import Curvature.Optical.Massive.Slice.Negative.Agreement
import Curvature.Optical.Massive.Graph.Perturbation.Scalar

/-!
# Local data for the gradient equation

The cutoff on the negative-order input has a global multiplier bound.
For the first application of the inverse to the localized curvature
term we only need membership. The bound of the compactly supported
smooth coefficient can depend on the centre of the disk at this stage.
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

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {C₀ h η : ℝ} (P : Small C₀ h η)

variable {θ : X → ℝ} {B : ℝ} (hθ : ContDiff ℝ ∞ θ)

omit [CompleteSpace W] [CompleteSpace V] in
theorem scalar_swap {m : X → ℝ} (hm : ContDiff ℝ ∞ m) (A : W →L[ℂ] V)
    (u : Hessian.Dist W) :
    Hessian.scalar hθ (Hessian.scalar hm (Hessian.matrix A u)) =
      Hessian.scalar hm (Hessian.matrix A (Hessian.scalar hθ u)) := by
  refine Subtype.ext (funext fun φ => ?_)
  simp only [Hessian.scalar_apply,Hessian.matrix_apply]
  apply congrArg A
  apply congrArg u.val
  ext x
  simp only [Graph.Perturbation.test_apply,mul_left_comm]

theorem scalar_physical {s : ℝ} (hs : 0 ≤ s) (u v : Hs s 2 W)
    (he : ⇑(Hs.physical hs v) =ᵐ[volume] fun x => θ x • Hs.physical hs u x) :
    complexInjection s v = Hessian.scalar hθ (complexInjection s u) := by
  refine Subtype.ext (funext fun φ => ?_)
  rw [Hessian.scalar_apply,complexInjection_apply,complexInjection_apply,
    Hs.action_physical hs,Hs.action_physical hs]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [hx,Sobolev.VectorDistribution.schwartz_apply,Graph.Perturbation.test_apply]
  rw [mul_comm,mul_smul,Complex.coe_smul]

variable [FiniteDimensional ℂ W]

theorem local_source (χ : Cutoff) (hB : 1 ≤ B) (hb : ∀ x, |θ x| ≤ 1)
    (hg : eLpNorm (fderiv ℝ θ) 2 volume ≤ ENNReal.ofReal B)
    (f : Hs (-(1/2)) 2 W) :
    ∃ z : Hs (-(1/2)) 2 W, ‖z‖ ≤ Graph.Perturbation.scalarCost * B * ‖f‖ ∧
      complexInjection (-(1/2)) z = Hessian.scalar hθ (complexInjection (-(1/2)) f) := by
  obtain ⟨A⟩ := Graph.Perturbation.scalar hθ χ (Or.inr rfl)
    (fun x => (hb x).trans hB) hg
  obtain ⟨T⟩ := Planar.Multiplier.lists (E := W) hθ A
  exact ⟨T.op f,T.op.le_of_opNorm_le T.bound f,Subtype.ext (funext (T.distribution f))⟩

theorem compact_curvature (hk : HasCompactSupport θ) (A : W →L[ℂ] V) (u : Hs 1 2 W) :
    ∃ z : Hs (-(1/2)) 2 V, complexInjection (-(1/2)) z =
      Hessian.scalar hθ (Hessian.scalar (Hessian.gauss_smooth P.toPlane)
        (Hessian.matrix A (complexInjection 1 u))) := by
  have hm := (Hessian.gauss_smooth P.toPlane).mul hθ
  obtain ⟨K,hK⟩ := (hk.mul_left (f := P.gauss)).exists_bound_of_continuous hm.continuous
  obtain ⟨T⟩ := Graph.Perturbation.at_zero hm (fun x => (Real.norm_eq_abs _).symm.trans_le (hK x))
  obtain ⟨U⟩ := Planar.Multiplier.lists (E := W) hm T
  have h₀ : -(1/2:ℝ) ≤ 0 := by norm_num
  refine ⟨Flat.matrix _ A (Hs.lower h₀ (U.op (Hs.lower zero_le_one u))),
    Subtype.ext (funext fun φ => ?_)⟩
  rw [Flat.matrix_test,Graph.lower_distribution,U.distribution,Graph.lower_distribution,
    Hessian.scalar_apply,Hessian.scalar_apply,Hessian.matrix_apply]
  apply congrArg A
  apply congrArg (complexInjection 1 u).val
  ext x
  simp only [testProduct_apply,Planar.Multiplier.coeff,Graph.Perturbation.test_apply,
    Complex.ofReal_mul,mul_assoc]

end Curvature.Optical.Massive.Slice
