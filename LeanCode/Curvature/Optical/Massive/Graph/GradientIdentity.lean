import Curvature.Optical.Massive.Graph.Differentiated
import Curvature.Optical.Massive.Graph.Equivalent

/-!
# The closed gradient in frame coordinates

For `st:fd110-1:graph`, identify the Fourier gradient with the
gradient in the area graph. In particular the latter has the stated
distributional interpretation on every vector of its domain.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis)
open Sobolev.VectorDistribution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η}

namespace Derivative

variable (R : Derivative D P 0 1 C)

theorem graph_gradient (u : Hs 1 2 W) :
    zero P (D.gradient₁ P.toPlane (R.graphMap u)) = R.out u := by
  have hc : IsClosed {z | zero P (D.gradient₁ P.toPlane (R.graphMap z)) = R.out z} :=
    isClosed_eq ((zero P).continuous.comp
      ((D.gradient₁ P.toPlane).continuous.comp R.graphMap.continuous)) R.out.continuous
  refine closure_minimal ?_ hc (physical_dense zero_le_one u)
  rintro z ⟨f,hf,hk,he⟩
  change zero P (R.assemble z) = R.out z
  apply complexInjection_injective 0
  rw [zero_injection,R.out_smooth z hf he,localClass_smooth
    (D.grad_smooth P.toPlane hf) (R.assemble_smooth z hf he)]

theorem graph_test (u : Hs 1 2 W) (φ : Test 2 ℂ) (i : Fin 2) :
    (L1Loc.injection (localClass P.leaf (D.gradient₁ P.toPlane (R.graphMap u)))).val φ i =
      (D.weakGrad P.toPlane i (localClass P.leaf (D.include₁ P.toPlane (R.graphMap u)))).val φ := by
  rw [← zero_injection,R.graph_gradient,R.out_test,R.graphMap_value,write_local]

end Derivative

namespace Models

variable (M : Models D P C) (hd : D.Clifford)

theorem gradient_eq (u : D.gradGraph P.toPlane) :
    zero P (D.gradient₁ P.toPlane u) = M.gradient.out (M.lift hd u) := by
  have he : M.gradient.graphMap (M.lift hd u) = u :=
    (M.lift hd).symm_apply_apply u
  rw [← M.gradient.graph_gradient,he]

include M hd in
theorem gradient_test (u : D.gradGraph P.toPlane) (φ : Test 2 ℂ) (i : Fin 2) :
    (L1Loc.injection (localClass P.leaf (D.gradient₁ P.toPlane u))).val φ i =
      (D.weakGrad P.toPlane i (localClass P.leaf (D.include₁ P.toPlane u))).val φ := by
  have he : M.gradient.graphMap (M.lift hd u) = u :=
    (M.lift hd).symm_apply_apply u
  exact he ▸ M.gradient.graph_test (M.lift hd u) φ i

end Models
end Curvature.Optical.Massive.Graph
