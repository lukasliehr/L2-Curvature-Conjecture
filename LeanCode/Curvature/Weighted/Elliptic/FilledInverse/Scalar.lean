import Curvature.Weighted.Elliptic.Forward.End.Bounds
import Curvature.Weighted.Elliptic.Forward.Linear
import Curvature.Weighted.Euclidean.Solution

/-!
# Scalar error identity for the weak operator

For `st:weighted-elliptic-b:filled-inverse`, take the Euclidean
and variable-coefficient expressions on the very same jets of z.
Only the comparison between ambient and restricted jets is a.e.
The algebra below holds for every pointwise array.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Γ Mat)
open Harmonic (metricMatrix)

theorem euclidean_trace (z : X → ℝ) (x : X) :
    Euclidean.laplace z x = ∑ i, ∑ j, (1 : Mat 3) i j * hessian ⊤ z x i j := by
  simp [Euclidean.laplace,Curvature.Elliptic.laplacian,Matrix.one_apply,ite_mul]

theorem error_identity (G : X → Mat 3) (v z : X → ℝ) (x : X) :
    Geometric.operator ⊤ G v z x + Euclidean.laplace z x =
      (∑ i, ∑ j, (1-(G x)⁻¹) i j * hessian ⊤ z x i j) +
      (∑ k, drift G x k * gradient ⊤ z x k) + v x * z x := by
  rw [Geometric.operator,laplace_drift,euclidean_trace]
  simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

theorem error_bound (G : X → Mat 3) (v z : X → ℝ) (x : X) :
    ‖weight x * (Geometric.operator ⊤ G v z x + Euclidean.laplace z x)‖ ≤
      ‖1-(G x)⁻¹‖ * Ordered.second z x + ‖drift G x‖ * Ordered.first z x +
        ‖weight x * v x‖ * ‖z x‖ := by
  rw [error_identity,norm_mul,Real.norm_of_nonneg (weight_pos _).le]
  have hw := (weight_pos x).le
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add,norm_mul,norm_mul,Real.norm_of_nonneg hw]
  refine add_le_add ?_ (le_of_eq (mul_assoc ..).symm)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  simp only [Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (add_le_add (scalar_contraction _ _)
    (drift_gradient ..)) hw).trans_eq ?_
  unfold Ordered.first Ordered.second
  ring

namespace AtlasData

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (i : Fin A.ne)

def endJ (V : M → ℝ) (z : X → ℝ) :=
  Geometric.operator (exterior A.R₀) (metricMatrix (A.ends i) g) (V ∘ (A.ends i).symm) z

theorem localJ_end (V u : M → ℝ) :
    Operator.localJ g V u (A.ends i) = A.endJ i V (u ∘ (A.ends i).symm) := by
  have he : target (A.ends i) = exterior A.R₀ := TopologicalSpace.Opens.ext (A.end_target i)
  rw [Operator.localJ,endJ,he]

theorem endJ_eq (V : M → ℝ) {z : X → ℝ} (hz : LocalSobolev ⊤ 2 z) :
    A.endJ i V z =ᵐ[vol (exterior A.R₀)]
      Geometric.operator ⊤ (metricMatrix (A.ends i) g) (V ∘ (A.ends i).symm) z := by
  filter_upwards [Geometric.laplace_restrict (metricMatrix (A.ends i) g) hz
    (le_top : exterior A.R₀ ≤ ⊤)] with x hx
  rw [endJ,Geometric.operator,Geometric.operator,hx]

end AtlasData
end Curvature.Weighted.Elliptic
