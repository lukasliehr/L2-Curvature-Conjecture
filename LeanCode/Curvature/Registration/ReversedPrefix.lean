import Curvature.Registration.ReversedPrefix.Acceleration
import Curvature.Registration.ReversedPrefix.Graphs

/-!
# Registering a development against a common exterior wave

Step 4 of `st:fd217-1:registration`. The chosen height, derivative
bound and acceleration bound fix the graph time before the exterior
centre is specified. The physical slab is the actual prefix, and the
two forms used at the reversed terminal face are the labelled data
with the sign of the second form reversed.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Development

open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)
open Registration
open Registration.Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth)
    {b a A B : ℝ} (hb : 0 < b) (hbJ : Icc 0 b ⊆ J.carrier)

include hd in
theorem reversed_prefix_graphs (hA : 0 ≤ A) (hB : 1 ≤ B)
    (ht : b ≤ SmallGraph.delta a (1/100) A B)
    (hn : ∀ p : M, t p ∈ Icc 0 b → lapse I g t p ≤ 1)
    (ha : ∀ p : M, t p ∈ Icc 0 b → Real.sqrt (g p (d.normalAcceleration p) (d.normalAcceleration p)) ≤ A)
    {x : D.M} {G : Target → Chart.Form Target} {χ : OpenPartialHomeomorph D.M X}
    (H : EndModel.Match D x a B G χ) : WaveHit.prefixGraphs d hb hbJ G a χ := by
  let K := Time.Domain.closedInterval hb
  let C := TimeCut.restrict d.space (K := K) hbJ
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
  let P := d.physical_prefix hb hbJ
  have hs : P.Smooth := d.physical_prefix_smooth hd hb hbJ
  obtain ⟨hg,hk⟩ := d.physical_prefix_data hb hbJ
  refine ⟨P,hs,P.graphs_of_match hs (d.physical_prefix_vacuum hb hbJ) hg hk hA hB ht ?_ ?_ H⟩
  · intro p
    exact (C.lapse d.space.slab.metric d.space.slab.clock p).trans_le (hn p.val p.property)
  · intro p
    rw [C.metric_apply,d.physical_prefix_acceleration hd hb hbJ]
    exact ha p.val p.property

end Curvature.Development
