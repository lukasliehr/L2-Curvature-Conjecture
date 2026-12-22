import Curvature.Exterior.Column.Ambient.Space
import Curvature.Exterior.Column.Identities.Model

/-!
# Ricci tensor and clock acceleration on the physical column

For `st:fd094-1:comparison`, the ambient derivative is computed
on the entire open extension. Ricci vanishing uses agreement on
the nondegenerate interval and continuity at the two faces.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X Sym)
open Einstein.BottomConstraints (NormalExtension ambient domain Data)

local notation "D₄" => 𝓘(ℝ,X)
local notation "T" => Einstein.BottomConstraints.normal

attribute [local instance] charts leafManifold

variable {S : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ)

theorem vacuum (d : Data S univ n g) {z : X} (hz : z ∈ domain S univ) :
    (space A ha).slab.metric.toSmoothMetric.ricciJet 0 z = 0 :=
  Identities.ricci A ha _ d hz

theorem normal_derivative (z v : X) :
    (space A ha).slab.metric.toSmoothMetric.vectorDerivative (normal D₄ (ambientMetric A) clock)
      z v = fderiv ℝ (T A.N) z v + Chart.christoffel (ambient A.N A.G) z v (T A.N z) :=
  Identities.derivative A ha _ (normal_eq A ha) z v

theorem acceleration_eq (_d : Data S univ n g) {z : X} (_hz : z ∈ domain S univ) :
    (space A ha).slab.metric.toSmoothMetric.vectorDerivative (normal D₄ (ambientMetric A) clock)
      z (normal D₄ (ambientMetric A) clock z) =
      fderiv ℝ (T A.N) z (T A.N z) +
        Chart.christoffel (ambient A.N A.G) z (T A.N z) (T A.N z) := by
  rw [normal_eq A ha]
  exact normal_derivative A ha z _

end Curvature.Exterior.Column
