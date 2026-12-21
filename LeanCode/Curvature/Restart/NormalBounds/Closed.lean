import Curvature.Restart.NormalBounds.Compact
import Curvature.Restart.NormalBounds.Equations
import Curvature.Restart.EndAtlas

/-!
# Admissibility from the original end path

Any of the allowed radial relabelings can be used at the terminal
step of Lemma 133.16. The same atlas works over the entire interval.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix volumeMeasure)
open Temporal (Leaf)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant tensorSize)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index exterior)
open Sobolev (classicalGradient)
open Restart.NormalBounds (ChartBound U)

local notation "S" => 𝓘(ℝ,X)
universe u
variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth) (H : EndData D)
    {b : ℝ} (hb : 0 < b) (hJ : J.carrier = Icc 0 b)

open Restart.NormalBounds (tail tail_large)
open Restart.EndAtlas (Change End endAtlas)

include hd hb hJ

theorem closed_change {L : ℝ}
    (path : Restart.Exterior.Path J.carrier (tail H) (d.endG H) (d.endK H) L)
    (Ψ : Change (tail H+1)) :
    (endAtlas d (End.ofEndData H) (tail_large H) Ψ).WeightedContinuous ∧ d.Admissible :=
  Restart.EndAtlas.of_path d hd hb hJ (End.ofEndData H) (tail_large H) Ψ path

theorem closed_of_path {L : ℝ}
    (path : Restart.Exterior.Path J.carrier (tail H) (d.endG H) (d.endK H) L) :
    d.Admissible ∧ ∃ a : d.space.EndAtlas univ, a.WeightedContinuous := by
  let Ψ := Change.radial (show 1 < tail H + 1 by linarith [tail_large H,H.pos])
  obtain ⟨hw,ha⟩ := d.closed_change hd H hb hJ path Ψ
  exact ⟨ha,_,hw⟩

end Curvature.Development
