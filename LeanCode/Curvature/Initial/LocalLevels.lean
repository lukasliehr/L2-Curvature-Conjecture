import Curvature.Initial.LocalLevels.Levels
import Curvature.Initial.LocalLevels.Smooth

/-!
# Local regular level foliation

Definition `st:fm059-1:local-levels`. The two tangential slots, mixed
one-form and normal component are defined without a choice of frame.
The metric tensor pairing restricts to the double sum in every leaf
orthonormal basis, without any symmetry hypothesis on the tensor.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)

/-- Normal component of the ambient tensor. -/
def normalPart (g T : BilinearField I M) (u : M → ℝ) (p : M) : ℝ :=
  T p (normal g u p) (normal g u p)

namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

variable (s : ℝ)

/-- The leaf one-form obtained by putting the normal in the first slot. -/
def mixed (T : BilinearField I M) (q : level U u s) :
    letI := (D.embedded s).charted
    Dual ℝ (TangentSpace J q) :=
  letI := (D.embedded s).charted
  ((T q.val (normal g u q.val)).comp (D.incl s q)).toLinearMap

theorem mixed_apply (T : BilinearField I M) (q : level U u s) :
    letI := (D.embedded s).charted
    ∀ v, D.mixed s T q v = T q.val (normal g u q.val) (D.incl s q v) := fun _ => rfl

theorem theta_restrict (q : level U u s) :
    letI := (D.embedded s).charted
    ∀ v w, D.restrict s D.theta q v w =
      g q.val (D.metric.vectorDerivative (normal g u) q.val (D.incl s q v)) (D.incl s q w) := by
  letI := (D.embedded s).charted
  intro v w
  rw [D.restrict_apply, D.theta_apply, D.proj_incl, D.proj_incl]

/-- Metric pairing of the two restricted tensors. -/
def contraction (T : BilinearField I M) (q : level U u s) : ℝ :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  Tensor.metricPair ((D.riemannian s).flat q) 0 2
    (Tensor.ofFormField (D.restrict s D.theta) q) (Tensor.ofFormField (D.restrict s T) q)

theorem exists_frame (q : level U u s) :
    letI := (D.embedded s).charted
    ∃ e : Basis (Fin 2) ℝ (TangentSpace J q), Observer.OrthoFrame (D.gamma s q).toBilinForm e := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  have h : finrank ℝ Plane = 2 := by simp [Plane]
  have he := (D.riemannian s).exists_ortho q
  rw [h] at he
  exact he

theorem contraction_eq_sum (T : BilinearField I M) (q : level U u s) :
    letI := (D.embedded s).charted
    ∀ e : Basis (Fin 2) ℝ (TangentSpace J q), Observer.OrthoFrame (D.gamma s q).toBilinForm e →
      D.contraction s T q = ∑ i, ∑ j,
        D.theta q.val (D.incl s q (e i)) (D.incl s q (e j)) *
        T q.val (D.incl s q (e i)) (D.incl s q (e j)) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite J q
  intro e he
  have H (i j) : (D.riemannian s).flat q (e i) (e j) = if i = j then 1 else 0 := he i j
  rw [contraction, Tensor.metricPair_ortho H, Bochner.sum_rank_two]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Tensor.components_eq_evaluate, Tensor.ofFormField, Tensor.ofBilinear_apply]
  rfl

end Data
end Curvature.Initial.LocalLevels
