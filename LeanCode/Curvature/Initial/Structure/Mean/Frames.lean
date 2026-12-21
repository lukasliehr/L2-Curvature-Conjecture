import Curvature.Initial.LevelData.TraceSplit

/-!
# Tangential traces for the Riccati equation
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Tensor.WeightedContractions
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)


variable (s : ℝ) (x : level U u s)

/-- The vanishing double normal component suffices here. Neither
of the mixed components has to vanish. -/
theorem trace_tangent (A : LinearMap.BilinForm ℝ (TangentSpace I x.val))
    (hA : A (normal g u x.val) (normal g u x.val) = 0) :
    letI := (D.embedded s).charted
    ∀ e : Basis (Fin 2) ℝ (TangentSpace J x), Observer.OrthoFrame (D.gamma s x).toBilinForm e →
      LinearMap.trace ℝ _ ((D.metric.flat x.val).symm.toLinearMap.comp A) =
        ∑ i, A (D.incl s x (e i)) (D.incl s x (e i)) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro e he
  let j := (D.incl s x).toLinearMap
  let B := ((D.riemannian s).flat x).symm.toLinearMap.comp (A.comp j j)
  have hb (v w) : A (D.incl s x v) (D.incl s x w) = D.gamma s x (B v) w :=
    ((D.riemannian s).sharp_apply ((A.comp j j) v) w).symm
  rw [D.trace_split s x A B hb, hA, add_zero, LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact Finset.sum_congr rfl fun i _ => (he.coord _ i).symm.trans (hb _ _).symm

theorem normSq_tangent :
    letI := (D.embedded s).charted
    ∀ e : Basis (Fin 2) ℝ (TangentSpace J x), Observer.OrthoFrame (D.gamma s x).toBilinForm e →
      D.normSq x.val = ∑ i, D.thetaSq x.val (D.incl s x (e i)) (D.incl s x (e i)) := by
  refine D.trace_tangent s x (D.thetaSq x.val) ?_
  have h : D.shape x.val (normal g u x.val) = 0 := by
    apply D.metric.nondegenerate x.val
    ext w
    rw [D.shape_lower, D.theta_apply, D.proj_normal x.property.1, map_zero, map_zero]
    rfl
  rw [D.thetaSq_apply, h, map_zero]

theorem leafLaplace_ortho (f : M → ℝ) :
    letI := (D.embedded s).charted
    ∀ e : Basis (Fin 2) ℝ (TangentSpace J x), Observer.OrthoFrame (D.gamma s x).toBilinForm e →
      D.leafLaplace s f x = ∑ i, Tensor.evaluate Fin.elim0 ![e i,e i] (D.leafHessian s f x) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite J x
  intro e he
  rw [leafLaplace, tensor_trace (D.riemannian s), LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (he.coord _ i).symm.trans ?_
  exact ((D.riemannian s).sharp_apply (Optical.bilinear (D.leafHessian s f x) (e i)) _).trans
    (Optical.bilinear_apply _ _ _)

end Data
end Curvature.Initial.LocalLevels
