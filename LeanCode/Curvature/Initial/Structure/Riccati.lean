import Curvature.Initial.Structure.Motion
import Curvature.Initial.Structure.Acceleration
import Curvature.Initial.Structure.NormalSlots
import Curvature.Initial.Structure.Surface

/-!
# The level Riccati identities

Lemma 49.9(c). Extend the first argument with values in the
tangent planes of nearby levels. The two acceleration products
cancel by the derivative formula for the lapse gradient.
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

local notation "N" => normal g u

theorem normal_derivative_theta {p : M} (hp : p ∈ U) (v w : TangentSpace I p)
    (hv : mvfderiv I u p v = 0) :
    D.normalTheta p v w =
      - D.metric.four p (N p) v (N p) w +
      g p (D.metric.vectorDerivative D.alpha p v) w - D.thetaSq p v w -
      g p (D.alpha p) v * g p (D.alpha p) w := by
  obtain ⟨X,hX,rfl⟩ := prescribed p v
  obtain ⟨Y,hY,rfl⟩ := prescribed p w
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have ht := D.smooth_proj ho inter_subset_left (hX.mono inter_subset_right)
  have he := D.normalTheta_action ho inter_subset_left hm ht (hY.mono inter_subset_right)
  have hh := D.theta_normal_motion ho inter_subset_left hm ht (hY.mono inter_subset_right)
    (fun q hq => D.proj_tangent hq.1 (X q))
  exact (by simpa only [D.proj_of_tangent hv] using he.trans hh)

theorem riccati :
    letI := (D.embedded s).charted
    ∀ v w : TangentSpace J x,
      D.normalTheta x.val (D.incl s x v) (D.incl s x w) +
      (lapse g u x.val)⁻¹ * Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s (lapse g u) x) +
      D.thetaSq x.val (D.incl s x v) (D.incl s x w) +
      D.metric.four x.val (N x.val) (D.incl s x v) (N x.val) (D.incl s x w) = 0 := by
  letI := (D.embedded s).charted
  intro v w
  have hv := (D.tangent_iff s x _).mp ⟨v,rfl⟩
  rw [D.normal_derivative_theta x.property.1 _ _ hv,D.alpha_derivative s x v w]
  ring

theorem riccati_ricci :
    letI := (D.embedded s).charted
    ∀ v w : TangentSpace J x,
      D.normalTheta x.val (D.incl s x v) (D.incl s x w) +
      (lapse g u x.val)⁻¹ * Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s (lapse g u) x) +
      D.mean x.val * D.theta x.val (D.incl s x v) (D.incl s x w) -
      D.gaussCurvature s x * D.gamma s x v w =
      -D.metric.ricciValue x.val (D.incl s x v) (D.incl s x w) := by
  letI := (D.embedded s).charted
  intro v w
  exact (D.riccati_iff s x v w _ _).mp (D.riccati s x v w).symm

end Data
end Curvature.Initial.LocalLevels
