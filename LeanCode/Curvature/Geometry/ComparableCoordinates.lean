import Curvature.Geometry.EuclideanComparison
import Curvature.Harmonic.CompactBalls
import Curvature.Measure.MetricWeights

/-!
# Completeness in comparable coordinates

Part 7, `st:fm042-1:metric-comparison`. The length distance of a metric on `ℝ³` with
`Q⁻¹ δ ≤ g ≤ Q δ` lies between two multiples of the Euclidean distance, so it is
complete, and its topology is the connected Euclidean one. The covariant norms and the
density are the case `(0, j)` of the Cartesian comparison. The pointwise input is an
arbitrary finite family of tensors at one point, without any measurability.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Real Topology
noncomputable section

namespace Curvature

namespace IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [PreconnectedSpace M] {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

/-- The two formulations of sequential completeness agree on a connected manifold. -/
theorem lengthComplete_iff : hg.LengthComplete ↔ hg.SequentiallyComplete := by
  have he {ε : ℝ} (hε : 0 < ε) (x y : M) :
      hg.edist x y < ENNReal.ofReal ε ↔ hg.dist x y < ε := by
    rw [← hg.ofReal_dist, ENNReal.ofReal_lt_ofReal_iff hε]
  constructor <;> intro h u hu <;> refine h u fun ε hε => ?_ <;> obtain ⟨N, hN⟩ := hu ε hε
  · exact ⟨N, fun m hm n hn => (he hε _ _).mpr (hN m hm n hn)⟩
  · exact ⟨N, fun m hm n hn => (he hε _ _).mp (hN m hm n hn)⟩

end IsRiemannian

namespace ComparableCoordinates

open MetricWeights

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {g : BilinearField I X} (hg : IsRiemannian I g) {Q : ℝ}

/-- The length metric is complete and connected and is comparable to the Euclidean one. -/
theorem complete (hQ : 1 ≤ Q) (h : Comparable g Q) :
    (∀ x y : X, √(Q⁻¹) * ‖x-y‖ ≤ hg.dist x y ∧ hg.dist x y ≤ √Q * ‖x-y‖) ∧
    @ConnectedSpace X hg.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
    @CompleteSpace X hg.metric.toUniformSpace ∧ hg.SequentiallyComplete ∧ hg.LengthComplete := by
  obtain ⟨hd, hs, hc⟩ := hg.metric_comparison (inv_pos.mpr (zero_lt_one.trans_le hQ))
    ((inv_le_one_of_one_le₀ hQ).trans hQ) h
  exact ⟨hd, inferInstanceAs (ConnectedSpace X), hc, hs, hg.lengthComplete_iff.mpr hs⟩

/-- All assertions with the given constant `Q`. The index type `ι` carries the finite
Euclidean labels of a family of covariant tensors with `j` indices. -/
theorem metric_comparison (hQ : 1 ≤ Q) (h : Comparable g Q) :
    @ConnectedSpace X hg.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
    @CompleteSpace X hg.metric.toUniformSpace ∧ hg.LengthComplete ∧
    (∀ {ι : Type*} [Fintype ι] (j : ℕ) (x : X) (U : ι → Tensor X 0 j),
      Q ^ (-((j : ℝ)/2)) * cartesian U ≤ length hg x U ∧
      length hg x U ≤ Q ^ ((j : ℝ)/2) * cartesian U) ∧
    hg.volumeMeasure b₃ = volume.withDensity (fun x => ENNReal.ofReal √(matrix g x).det) ∧
    ∀ x, Q ^ (-(3:ℝ)/2) ≤ √(matrix g x).det ∧ √(matrix g x).det ≤ Q ^ (3/2:ℝ) := by
  obtain ⟨-, hc, hm, -, hl⟩ := complete hg hQ h
  refine ⟨hc, hm, hl, fun {ι} _ j x U => ?_, volume_eq hg, fun x =>
    ⟨(matrix_bounds hg hQ h x).1, (matrix_bounds hg hQ h x).2.1⟩⟩
  simpa only [zero_add] using pointwise hg hQ h x U

end ComparableCoordinates
end Curvature
