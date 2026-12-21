import Curvature.Initial.Structure.Riccati
import Curvature.Initial.Structure.Mean
import Curvature.Initial.Structure.Codazzi
import Curvature.Initial.Structure.Hessian

/-!
# Structure identities of a foliation by regular levels

Lemma 49.9 (`st:initial-angular:structure`). The normal derivative
decomposition and Hessian formulas feed the Riccati identities.
The traced identity holds on every level. The phase relation is
only needed for the final lapse equation.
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


theorem normal_mean_evolution :
    normalAction g u D.mean x.val =
      -(lapse g u x.val)⁻¹ * D.leafLaplace s (lapse g u) x -
        D.normSq x.val - D.metric.ricciValue x.val (normal g u x.val) (normal g u x.val) :=
  D.mean_evolution s x (D.normalTheta_normal_normal x.property.1) (D.riccati s x)

theorem lapse_equation (k : BilinearField I M)
    (hphase : ∀ r ∈ U, D.mean r - normalPart g k u r = 1 - lapse g u r) :
    D.mean x.val - normalPart g k u x.val = 1 - lapse g u x.val ∧
      D.phaseOperator s (lapse g u) x = D.phaseSource k x.val :=
  D.phase_eq s x k hphase (D.normal_mean_evolution s x)

end Data
end Curvature.Initial.LocalLevels
