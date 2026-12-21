import Curvature.Sharp.Frame.Components
import Curvature.Geometry.Temporal.Interior.Model

/-!
# The spatial covariant derivative in the identity chart

The plane has its actual tangent model at each point. We write
the covariant derivative first as a tensor, then give exactly
the array formula in the fixed coordinate basis.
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

def spatial (P : Comparable K) (F : X → Tensor X p q) (x v : X) : Tensor X p q :=
  Tensor.covAt basis P.riemannian.toSmoothMetric (fun y => F y) x v

def spatialGradient (P : Comparable K) (F : X → Tensor X p q) (x : X) : Tensor X p (q+1) :=
  Tensor.covariantDerivative basis P.riemannian.toSmoothMetric (fun y => F y) x

theorem spatial_insert (P : Comparable K) (F : X → Tensor X p q) (x v : X) :
    Tensor.insert 0 v (spatialGradient P F x) = spatial P F x v :=
  Tensor.covariantDerivative_insert basis P.riemannian.toSmoothMetric (fun y => F y) x v

namespace Spatial

def array (e : Basis₂) (u : Tensor X p q) : Entries (Fin 2) p q :=
  Matrix.of fun I J => Tensor.components e p q u (I,J)

def directional (F : X → Tensor X p q) (x v : X) : Entries (Fin 2) p q :=
  Matrix.of fun I J => fderiv ℝ (fun y => Tensor.components basis p q (F y) (I,J)) x v

def gamma (P : Comparable K) (x v : X) := frameMatrix basis (Chart.christoffel P.g x v)

theorem gamma_apply (P : Comparable K) (x : X) (i a b : Fin 2) :
    gamma P x (axis i) a b = P.Γ a i b x := by
  rw [gamma,Tensor.frameMatrix_apply,Basis.dualBasis_apply]
  simp [basis,Sobolev.axis,Heat.Plane.Comparable.Γ]

theorem preferred_eq (x : X) : Tensor.preferred basis x = basis := by
  ext1 i
  rw [Tensor.preferred,Atlas.coordinateBasis_apply,Atlas.differential_symm_apply]
  change mfderiv I₀ I₀ (id : X → X) x (basis i) = _
  rw [mfderiv_id]
  rfl

theorem model_eq (x v : X) : Tensor.modelDirection X x v = v := by
  rw [Tensor.modelDirection,Atlas.differential_apply]
  change mfderiv I₀ I₀ (id : X → X) x v = _
  rw [mfderiv_id]
  rfl

theorem inChart_eq (F : X → Tensor X p q) (x : X) (I : Word p) (J : Word q) :
    Tensor.inChart basis (chartAt X x) (fun y => F y) I J =
      fun y => Tensor.components basis p q (F y) (I,J) := by
  funext y
  have he := Tensor.inChart_apply basis (chart_mem_maximalAtlas (I := I₀) (n := ∞) y)
    (mem_chart_source X y) (fun y => F y) I J
  rw [show Atlas.coordinateBasis _ _ _ = basis from preferred_eq y] at he
  exact he

theorem spatial_array (P : Comparable K) (F : X → Tensor X p q) (x v : X) :
    array basis (spatial P F x v) =
      covar (gamma P x v) (array basis (F x)) (directional F x v) := by
  ext I J
  erw [array,Matrix.of_apply,spatial,Tensor.covAt,preferred_eq,LinearEquiv.apply_symm_apply,
    model_eq,Tensor.covarAt,Tensor.gamma]
  have hc : Curvature.Atlas.coefficients (chartAt X x) P.field = P.g :=
    Temporal.Interior.coefficients_refl _
  have hW : Tensor.chartArray basis (chartAt X x) (fun y => F y) x = array basis (F x) := by
    ext a b
    rw [Tensor.chartArray,Matrix.of_apply,inChart_eq]
    rfl
  have hD : Tensor.directional basis (chartAt X x) (fun y => F y) x v = directional F x v := by
    ext a b
    rw [Tensor.directional,Matrix.of_apply,inChart_eq]
    rfl
  erw [hc,show chartAt X x x = x from rfl,hW,hD]
  rfl

end Spatial
end Curvature.Sharp.Frame
