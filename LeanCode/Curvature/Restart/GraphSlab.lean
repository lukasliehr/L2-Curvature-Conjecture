import Curvature.Restart.GraphSlab.Open
import Curvature.Restart.GraphSlab.Levels

/-!
# Cauchy levels of the closed graph slab

Lemma 134.15. Use the actual graph map to identify the cut with
its image in the collar. The same cut carries the metric, clock,
boundary atlas and literal Cauchy leaves, including both caps.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open NormalFoliation (Data)
open Graph
open Graph.Clock (speed slope graphMap spatialGradient)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "A" => 𝓘(ℝ,ℝ × X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
    {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open TimeCut (Cut restricted restrict leafCharts)
local notation "A₄" => 𝓡∂ 4

variable {b : ℝ} (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ))

def cut (h : GraphProduct g₀ d f a C l U) (hb : 0 < b)
    (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ)) :
    TimeCut.Structure A (clock (J := J) (Y := Y)) (interval hb).toDomain :=
  letI := charts h
  restrict (space h) hJ

def point (f : J × Y → I) (hb : 0 < b) (z : Slab J Y hb) := graphMap f z.val

include h in
theorem embedding : Topology.IsEmbedding (point f hb) := by
  have he : Topology.IsEmbedding (graphMap f) := by
    have hh := Topology.IsEmbedding.subtypeVal.comp h.ordered.diffeo.toHomeomorph.isEmbedding
    exact hh
  exact he.comp Topology.IsEmbedding.subtypeVal

omit [TopologicalSpace Y] [ChartedSpace X Y] [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y]
    [SecondCountableTopology Y] in
theorem range : Set.range (point f hb) =
    graphMap f '' {q : J × Y | q.1.val ∈ Icc 0 b} := by
  ext p
  exact ⟨fun ⟨z,hz⟩ => ⟨z.val,z.property,hz⟩,fun ⟨z,hz,he⟩ => ⟨⟨z,hz⟩,he⟩⟩

theorem point_smooth : letI := (cut h hb hJ).charts
    ContMDiff A₄ A ∞ (point f hb) :=
  letI := (cut h hb hJ).charts
  h.ordered.graph_smooth.comp (cut h hb hJ).smooth

theorem point_invertible (z : Slab J Y hb) : letI := (cut h hb hJ).charts
    (mfderiv A₄ A (point f hb) z).IsInvertible := by
  let P := cut h hb hJ
  letI := P.charts
  letI := P.manifold
  have he : mfderiv A₄ A (point f hb) z =
      (mfderiv A A (graphMap f) z.val).comp (mfderiv A₄ A Subtype.val z) :=
    mfderiv_comp z (h.ordered.graph_smooth.mdifferentiable (by simp) z.val)
      (P.smooth.mdifferentiable (by simp) z)
  rw [he]
  exact (invertible h z.val).comp (P.invertible z)

theorem induced : letI := (cut h hb hJ).charts
    (cut h hb hJ).metric (metric d f) = inducedField A₄ A (point f hb) d.metric := by
  let P := cut h hb hJ
  letI := P.charts
  letI := P.manifold
  funext z
  have he : mfderiv A₄ A (point f hb) z =
      (mfderiv A A (graphMap f) z.val).comp (mfderiv A₄ A Subtype.val z) :=
    mfderiv_comp z (h.ordered.graph_smooth.mdifferentiable (by simp) z.val)
      (P.smooth.mdifferentiable (by simp) z)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [inducedField_apply,he]
  rfl

theorem point_clock (z : Slab J Y hb) : h.ordered.theta (point f hb z) =
    restricted clock (interval hb).toDomain z := h.ordered.theta_apply z.val

theorem cauchy :
    let K := (interval hb).toDomain
    let P := cut h hb hJ
    letI := P.charts
    letI := charts h
    let sub : K.carrier ⊆ (domain h).carrier := hJ
    letI := leafCharts (t := clock (J := J) (Y := Y)) sub
    let G := P.metric (metric d f)
    let T := restricted (clock (J := J) (Y := Y)) K
    IsManifold A₄ ∞ (Slab J Y hb) ∧ Temporal.Space A₄ G K T ∧
      (∀ s : K, IsManifold S ∞ (Temporal.Leaf K T s)) ∧
      (A₄).boundary (Slab J Y hb) = ⋃ s ∈ K.ends, T ⁻¹' {s} ∧
      ∀ s : K, Causal.Cauchy A₄ G (normal A₄ G T) ((A₄).boundary (Slab J Y hb)) T s.val := by
  let K := (interval hb).toDomain
  let P := cut h hb hJ
  letI := P.charts
  letI := charts h
  letI := leafManifold h
  have sub : K.carrier ⊆ (domain h).carrier := hJ
  letI := leafCharts (t := clock (J := J) (Y := Y)) sub
  have he := P.temporalSpace (space h) sub
  exact ⟨P.manifold,he,TimeCut.leafManifold sub,he.boundary_eq,levels h hb hJ (space h)⟩

end Curvature.Restart.GraphSlab
