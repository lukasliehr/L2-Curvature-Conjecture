import Curvature.Restart.GraphSlab.Open.Metric
import Curvature.Restart.GraphSlab.Open.Flat

/-!
# Temporal spacetime on the open graph product

Lemma `st:fd205-2:cauchy`, before cutting at the two endpoint
levels. The graph differential transports the metric and the
clock. Projection to the spatial labels identifies all literal
fibres, independently of the shape of the open wave image.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open Graph.Clock (graphMap)
open NormalFoliation (Data)
open Temporal (Leaf inclusion FlatChart)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
variable {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

theorem space : letI := charts h
    Temporal.Space A (metric d f) (domain h) clock := by
  letI := charts h
  letI := leafManifold h
  refine ⟨?_,?_,chartExtensions_of_smooth contMDiff_id,flatten h⟩
  · refine ⟨by simp [finrank_prod],by simp,lorentzian h,?_,timelike h,
      fun p => p.1.property,?_,?_,?_,inclusion_smooth h,immersion h⟩
    · exact (Coarea.scalar_contMDiff Coarea.ZeroShift.smooth_clock).of_le (by simp)
    · intro p
      change (A).IsInteriorPoint p ↔ clock p ∈ interior (J : Set ℝ)
      rw [J.isOpen.interior_eq]
      exact iff_of_true BoundarylessManifold.isInteriorPoint p.1.property
    · intro s
      ext p
      exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hp => ⟨⟨p,hp⟩,rfl⟩⟩
    · exact fun _ => Topology.IsEmbedding.subtypeVal
  · obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact Set.ext fun s => ⟨fun ⟨q,hq⟩ => hq ▸ q.1.property,fun hs => ⟨(⟨s,hs⟩,y),rfl⟩⟩

end Curvature.Restart.GraphSlab
