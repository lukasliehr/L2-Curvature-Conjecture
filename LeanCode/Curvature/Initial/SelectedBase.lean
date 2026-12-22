import Curvature.Initial.SelectedBase.Comparison

/-!
# The scalar packet base in the original chart

For `st:initial-bounds:selected-phase:geometry`, the auxiliary
metric, the phase and its graph are retained definitionally.
Only the comparison witnesses are added.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedBase
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q)
open Bounds (GraphData Φ deviation)
open PacketInput (Parameters Base)
open SelectedAngular (roundSize globalSize secondSize)
open ScalarAssembly (A1 A2 A3 Comparison kappa roundC2)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


def base (P : Parameters) {G g : Field} {u : Seed} {D ε : ℝ} (r : GraphData g u)
    (hflat : ∀ x : Space, 1 ≤ ‖x‖ → g x = 1) (h : PhysicalSeed.Result G g u (D*ε))
    (he : ε ∈ Ioc (0:ℝ) P.ε₀) (hD : D ≤ P.C) : Base P ε where
  g := g
  u := u
  graph := r
  flat x hx := hflat x ((by norm_num : (1:ℝ) ≤ 3/2).trans hx)
  comparison := comparison P h he hD
  determinant := determinant h

end Curvature.Initial.SelectedBase
