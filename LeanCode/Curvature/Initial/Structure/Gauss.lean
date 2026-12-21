import Curvature.Initial.LevelData.Traces

/-!
# Curvature and determinant of a regular level

Lemma 49.9 (`st:initial-angular:structure`), part (e).
The normal is Riemannian and the shape operator pairs its
positive covariant derivative with the second tangent vector.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels
open Hypersurface
variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Data
variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    (s : ℝ) (x : level U u s)

theorem det_two {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (e : Basis (Fin 2) ℝ W) (A : Module.End ℝ W) :
    LinearMap.det A =
      ((LinearMap.trace ℝ _ A)^2 - LinearMap.trace ℝ _ (A.comp A)) / 2 := by
  rw [← LinearMap.det_toMatrix e A,LinearMap.trace_eq_matrix_trace ℝ e,
    LinearMap.trace_eq_matrix_trace ℝ e,LinearMap.toMatrix_comp e e e,Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.trace_fin_two]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem determinant :
    D.detTheta s x = ((D.mean x.val)^2 - D.normSq x.val) / 2 := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite J x
  obtain ⟨e,_⟩ := D.exists_frame s x
  rw [D.mean_eq s x,D.normSq_eq s x]
  exact det_two e ((D.hypersurface s).shape x)

theorem gauss :
    D.gaussCurvature s x = D.metric.scalar x.val / 2 -
      D.metric.ricciValue x.val (normal g u x.val) (normal g u x.val) + D.detTheta s x := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  have he := (D.hypersurface s).riemannian_scalar x
  change (D.riemannian s).toSmoothMetric.scalar x - (D.hypersurface s).mean x ^ 2 +
    (D.hypersurface s).normSq x =
      D.metric.scalar x.val - 2*D.metric.ricciValue x.val (normal g u x.val) (normal g u x.val) at he
  rw [gaussCurvature,D.determinant,D.mean_eq s x,D.normSq_eq s x]
  linarith only [he]

theorem codazzi_form :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ a b c : TangentSpace J x,
      (D.hypersurface s).derivative x a b c - (D.hypersurface s).derivative x b a c =
        D.metric.four x.val (D.incl s x a) (D.incl s x b) (D.incl s x c) (normal g u x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro a b c
  exact ((D.hypersurface s).riemannian_codazzi x a b c).symm

theorem contracted_form :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v : TangentSpace J x,
      (D.hypersurface s).divergence x v -
      D.gamma s x (D.grad s (D.mean ∘ Subtype.val) x) v =
        D.metric.ricciValue x.val (normal g u x.val) (D.incl s x v) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v
  have he : (D.mean ∘ Subtype.val : level U u s → ℝ) = (D.hypersurface s).mean :=
    funext (D.mean_eq s)
  rw [he,grad,(D.riemannian s).gradient_pairing,(D.hypersurface s).momentum,one_mul]
  rfl

end Data
end Curvature.Initial.LocalLevels
