import Curvature.Graph.SmoothMap.Chart

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (read working extended patch larger label)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {T l : ℝ} {K : ℕ → ℝ}
    (c : Charts S δ T l K)

theorem whole_bound {z : Parameter D δ} (hz : z ∈ rectangle S D hd Λ T l) :
    ‖fderiv ℝ (whole S D he hr hd d hc c) z‖ ≤
      countCost S D hd Λ * first S D hd Λ T l K :=
  assemble_bound (Labels.transferCLM S (Labels.enumeration S) D he hr d hc δ)
    (localField S D he hr hd d hc c) (rectangle_open S D hd Λ T l) (localField_smooth S D he hr hd d hc c)
    (zero_le_one.trans (Labels.one_le_constant S D hd Λ))
    (transfer_bound S D hd d hc he hr (Labels.enumeration S))
    (zero_le_one.trans (le_max_left _ _)) hz fun i =>
      (c.estimates i).patchMap_bound (admissible S D he hr hd d hc c.time c.slope i) hz

set_option maxHeartbeats 1200000 in
theorem whole_lipschitz {z w : Parameter D δ} (hz : z ∈ rectangle S D hd Λ T l)
    (hw : w ∈ rectangle S D hd Λ T l) :
    ‖fderiv ℝ (whole S D he hr hd d hc c) z - fderiv ℝ (whole S D he hr hd d hc c) w‖ ≤
      countCost S D hd Λ * secondCostOn S D hd Λ T l K * ‖z-w‖ :=
  assemble_lipschitz (Labels.transferCLM S (Labels.enumeration S) D he hr d hc δ)
    (localField S D he hr hd d hc c) (rectangle_open S D hd Λ T l) (localField_smooth S D he hr hd d hc c)
    (zero_le_one.trans (Labels.one_le_constant S D hd Λ))
    (transfer_bound S D hd d hc he hr (Labels.enumeration S))
    (zero_le_one.trans (le_max_left _ _)) hz hw fun i =>
      (c.estimates i).patchMap_lipschitz (admissible S D he hr hd d hc c.time c.slope i) hz hw

end Curvature.Graph.SmoothMap
