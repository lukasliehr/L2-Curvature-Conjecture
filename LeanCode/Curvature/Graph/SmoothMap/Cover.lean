import Curvature.Graph.SmoothMap.Bounds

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

theorem whole_formula {z : Parameter D δ} (hz : z ∈ rectangle S D hd Λ T l)
    (h : Labels.Compatible S fun i =>
      (input S D he hr hd d hc i).localExpression (c.A i) (c.B i) z) (i : Labels.Index S) :
    read S i (d.atlas.yRepr δ (whole S D he hr hd d hc c z)) =ᵐ[(patch S i).μ]
      (input S D he hr hd d hc i).localExpression (c.A i) (c.B i) z :=
  Labels.transferCLM_agrees S (Labels.enumeration S) D he hr d hc δ
    (z := fun j => localField S D he hr hd d hc c j z)
    (fun j => (c.estimates j).patchMap_ae (admissible S D he hr hd d hc c.time c.slope j) hz) h i

theorem whole_initial (z : Parameter D δ) (f : Y → ℝ)
    (h : ∀ i, (input S D he hr hd d hc i).linearExpression (c.A i) (c.B i) z
      =ᵐ[(patch S i).μ] read S i f) :
    d.atlas.yRepr δ (fderiv ℝ (whole S D he hr hd d hc c) 0 z) =ᵐ[d.atlas.μ] f := by
  let rank := Labels.enumeration S
  let q := fun i => (input S D he hr hd d hc i).linearExpression (c.A i) (c.B i) z
  have heq : ∀ i, repr (fderiv ℝ (localField S D he hr hd d hc c i) 0 z) =ᵐ[(patch S i).μ] q i :=
    fun i => (c.estimates i).patchMap_initial
      (admissible S D he hr hd d hc c.time c.slope i) z
  have ht := Labels.transferCLM_repr S rank D he hr d hc δ (q := q)
    (z := fun i => fderiv ℝ (localField S D he hr hd d hc c i) 0 z) heq
  rw [whole,assemble_derivative _ _ (rectangle_open S D hd Λ T l)
    (localField_smooth S D he hr hd d hc c) (rectangle_zero S D hd Λ c.time c.slope)]
  exact ht.trans (Labels.transfer_unique S rank hg fun i => (h i).symm)

end Curvature.Graph.SmoothMap
