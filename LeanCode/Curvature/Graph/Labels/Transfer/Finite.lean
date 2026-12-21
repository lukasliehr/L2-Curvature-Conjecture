import Curvature.Graph.Labels.Transfer.Bounds

/-!
# Selection on finite-norm input arrays

Each chart supplies an actual class in its mixed array space.
The resulting class in the partition source space has the very
same representative as first-chart selection, up to null sets.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)

set_option synthInstance.maxHeartbeats 80000
open scoped Curvature.Weighted.Elliptic

/-- A tuple of scalar fields with the two required finite norms. -/
abbrev Sources (δ : ℝ) := ∀ i, (patch S i).Arrays (1/2-δ) ℝ

def sourceValues (δ : ℝ) (z : Sources S δ) (i : Index S) : X → ℝ := (z i).val.snd

theorem source_measurable (δ : ℝ) (z : Sources S δ) (i : Index S) :
    AEStronglyMeasurable (sourceValues S δ z i) (patch S i).μ := (Lp.memLp _).1

theorem source_size (δ : ℝ) (z : Sources S δ) (i : Index S) :
    (patch S i).size (1/2-δ) 2 (sourceValues S δ z i) = ‖z i‖ₑ :=
  (Spaces.Patch.enorm_eq (z i) EventuallyEq.rfl).symm

variable (rank : Index S ↪ ℕ)
variable [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (D : JacobiData Y)
variable (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
variable [MeasurableSpace Y] [BorelSpace Y]
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) {Λ : ℝ} (hc : E.Controlled g Λ)

variable (δ : ℝ)

include he hr hc in
theorem transfer_enorm (z : Sources S δ) :
    d.atlas.yNorm δ (transfer S rank (sourceValues S δ z)) ≤
      transferCost S D Λ δ * ∑ i, ‖z i‖ₑ := by
  simpa only [source_size] using transfer_bound S rank D he hr d hc δ _ (source_measurable S δ z)

include he hr hc in
theorem transfer_mem (z : Sources S δ) :
    d.atlas.MemY δ (transfer S rank (sourceValues S δ z)) := by
  have hm := transfer_measurable S rank hg (source_measurable S δ z)
  have ht := (transfer_enorm S rank D he hr d hc δ z).trans_lt
    (ENNReal.mul_lt_top (transferCost_finite S D Λ δ)
      (ENNReal.sum_lt_top.mpr (fun _ _ => enorm_lt_top)))
  obtain ⟨hl,hh⟩ := ENNReal.add_lt_top.mp ht
  exact ⟨⟨d.atlas.scalar_local (δ-2) hm hl,hl⟩,hm,hh⟩

def selected (z : Sources S δ) : d.atlas.Y δ :=
  d.atlas.toY δ (transfer_mem S rank D he hr d hc δ z)

theorem selected_ae (z : Sources S δ) :
    d.atlas.yRepr δ (selected S rank D he hr d hc δ z) =ᵐ[d.atlas.μ]
      transfer S rank (sourceValues S δ z) :=
  d.atlas.y_repr δ _

theorem selected_enorm (z : Sources S δ) :
    ‖selected S rank D he hr d hc δ z‖ₑ ≤ transferCost S D Λ δ * ∑ i, ‖z i‖ₑ :=
  (d.atlas.y_norm_of_ae δ _ (selected_ae S rank D he hr d hc δ z)).trans_le
    (transfer_enorm S rank D he hr d hc δ z)

end Curvature.Graph.Labels
