import Curvature.Sharp.Frame.Spatial.Transition

/-!
# Changing the covariant derivative to a moving basis

Apply the mixed-variance transition calculation to each line
in the plane. No regularity of the metric outside the given
spatial plane is involved.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)
open Tensor (Entries MatrixJet transition frameMatrix covar act)
variable {K : ℝ} {p q : ℕ}

local notation "I₀" => 𝓘(ℝ,X)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

namespace Spatial

theorem fixed_jet {F : X → Tensor X p q} (hF : Regular F) (x v : X) :
    MatrixJet (fun t => array basis (F (path x v t))) (array basis (F x))
      (directional F x v) := by
  refine ⟨by rw [path_zero],fun I J => ?_⟩
  have hh := ((hF I J).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (path_derivative x v)
  rw [path_zero] at hh
  exact hh

theorem array_transition (e : Basis₂) (u : Tensor X p q) :
    array e u = Tensor.act (transition basis e) (transition e basis) (array basis u) := by
  ext I J
  rw [Tensor.act_apply]
  exact Tensor.components_transition basis e u I J

end Spatial

namespace Leaf

open Spatial
variable (L : Leaf K)

def listD (F : X → Tensor X p q) (x v : X) : Entries (Fin 2) p q :=
  Matrix.of fun I J => fderiv ℝ (L.list F) x v (Fin.append I J)

theorem moving_jet {F : X → Tensor X p q} (hF : Regular F) (x v : X) :
    MatrixJet (fun t => array (L.e (path x v t)) (F (path x v t))) (array (L.e x) (F x))
      (L.listD F x v) := by
  refine ⟨by rw [path_zero],fun I J => ?_⟩
  have hh := (((L.smooth_iff F).mp hF).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (path_derivative x v)
  rw [path_zero] at hh
  let e : ListSpace (p+q) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.append I J)
  refine (e.hasFDerivAt.comp_hasDerivAt _ hh).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun _ => (components_append _ _ _ _ I J).symm

theorem spatial_moving {F : X → Tensor X p q} (hF : Regular F) (x v : X) :
    array (L.e x) (spatial L.P F x v) =
      covar (L.omegaMatrix x v) (array (L.e x) (F x)) (L.listD F x v) := by
  rw [array_transition,spatial_array]
  exact (Tensor.covar_transition (L.coframe_jet x v) (L.frame_jet x v)
    (fixed_jet hF x v) (L.moving_jet hF x v) (Eventually.of_forall fun _ =>
      array_transition _ _)).symm

end Leaf
end Curvature.Sharp.Frame
