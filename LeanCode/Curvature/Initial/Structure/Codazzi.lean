import Curvature.Initial.Structure.Gauss
import Curvature.Initial.Structure.Trace
import Curvature.Initial.Structure.Derivative

/-!
# Codazzi and its contraction on a level

For Lemma 49.9(e), evaluate the tensor covariant derivative
in the order derivative, first slot, second slot. The divergence
contracts the first two arguments. The trace derivative is the
leaf differential of the restriction of the ambient mean.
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

theorem codazzi :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ a b c : TangentSpace J x,
      Tensor.evaluate Fin.elim0 ![a,b,c] (D.derivativeTheta s x) -
        Tensor.evaluate Fin.elim0 ![b,a,c] (D.derivativeTheta s x) =
        D.metric.four x.val (D.incl s x a) (D.incl s x b) (D.incl s x c) (normal g u x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro a b c
  rw [D.derivativeTheta_eq,D.derivativeTheta_eq,D.codazzi_form]

theorem divergence_eq :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v : TangentSpace J x,
      Tensor.evaluate Fin.elim0 ![v] (D.divTheta s x) = (D.hypersurface s).divergence x v := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite J x
  intro v
  obtain ⟨e,he⟩ := D.exists_frame s x
  have hh : ∀ i j, (D.riemannian s).flat x (e i) (e j) = if i = j then 1 else 0 := he
  unfold divTheta
  rw [trace_three (L := (D.riemannian s).flat x) ((D.riemannian s).symm x) hh,
    (D.hypersurface s).divergence_eq_sum e he]
  exact Finset.sum_congr rfl fun _ _ => D.derivativeTheta_eq _ _ _ _ _

theorem contracted_codazzi :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v : TangentSpace J x,
      Tensor.evaluate Fin.elim0 ![v] (D.divTheta s x) -
      D.gamma s x (D.grad s (D.mean ∘ Subtype.val) x) v =
        D.metric.ricciValue x.val (normal g u x.val) (D.incl s x v) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v
  rw [D.divergence_eq,D.contracted_form]

end Data
end Curvature.Initial.LocalLevels
