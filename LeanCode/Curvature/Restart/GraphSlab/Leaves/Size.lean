import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.Graph.Intrinsic.Recovery

/-!
# Extended intrinsic sizes under the full leaf identification

Both the supremum of the second-form length and every derivative
order are computed on all points of the geometric leaf. No
representative of a component array is chosen here.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Restart.GraphSlab
open Graph
open Graph.Ordered (Parameters Solution)
open Graph.Intrinsic (datum sizeCost)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S" => 𝓘(ℝ,X)
universe u v w

def lengthSup (D : MaximalData) :=
  ⨆ x, ENNReal.ofReal (D.metric.tensorNorm (Tensor.ofFormField D.k x))

theorem lengthSup_eq (D D' : MaximalData) (e : Diffeomorph S S D.M D'.M ∞)
    (hm : inducedField S S e D'.g = D.g) (hk : inducedField S S e D'.k = D.k) :
    lengthSup D = lengthSup D' := by
  have he (x : D.M) : D.metric.tensorNorm (Tensor.ofFormField D.k x) =
      D'.metric.tensorNorm (Tensor.ofFormField D'.k (e x)) := by
    rw [IsometricPullback.form e hk,IsometricPullback.tensorNorm e D.metric D'.metric hm]
  unfold lengthSup
  simp_rw [he]
  exact Function.Surjective.iSup_comp e.surjective (fun y =>
    ENNReal.ofReal (D'.metric.tensorNorm (Tensor.ofFormField D'.k y)))

variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    {p : Parameters Z} {O : Output Z P} {α : ι} (s : Solution p O α)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

theorem transfer_size
    (τ : Ordered.graphInterval (Ordered.T Z/4) p.ρ₁ (p.C.{u,v} B) p.cJ)
    (D' : MaximalData.{w}) (e : Diffeomorph S S Y D'.M ∞)
    (hm : inducedField S S e D'.g = (datum s τ).g)
    (hk : inducedField S S e D'.k = (datum s τ).k) (q : ℕ) :
    lengthSup D' + D'.P q ≤ ENNReal.ofReal (sizeCost Z B q) := by
  rw [← lengthSup_eq (datum s τ) D' e hm hk,
    ← IsometricPullback.initial_size (datum s τ) D' e hm hk q]
  exact Intrinsic.persistence s τ q

end Curvature.Restart.GraphSlab
