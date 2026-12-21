import Curvature.Green.ProperComparison
import Curvature.Tensor.Derivative.Charts

/-!
# Controlled atlases on Riemannian three-manifolds

Definition 6.22 (`st:hilbert-b:controlled-atlas`). The finite family
of ends is separate from the countable covering by ball charts.
In particular its cardinality may be zero.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

/-- The upper and lower indices are independent ordered lists. Euclidean
norm on the array is the square sum over both lists, also in rank zero. -/
def chartComponents {r s : ℕ} (χ : OpenPartialHomeomorph M X) (T : Tensor.Field X M r s)
    (y : X) : EuclideanSpace ℝ (Tensor.Index (Fin 3) r s) :=
  WithLp.toLp 2 fun ij => Tensor.inChart Initial.basis χ T ij.1 ij.2 y

variable {g : BilinearField I M}

/-- (C1). The comparison is on the entire source of each chart. -/
structure ControlledEnds [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    (hg : IsRiemannian I g) (n : ℕ) (R₀ Λ : ℝ) where
  radius : 1 ≤ R₀
  one : 1 ≤ Λ
  chart : Fin n → OpenPartialHomeomorph M X
  atlas : ∀ i, chart i ∈ maximalAtlas I ∞ M
  target : ∀ i, (chart i).target = (exterior R₀ : Set X)
  disjoint : Pairwise fun i j => Disjoint (chart i).source (chart j).source
  closed : ∀ i R, 2*R₀ ≤ R → IsClosed (closedTail (chart i) R)
  compact : ∀ R, 2*R₀ ≤ R → IsCompact (endCore chart R)
  comparison : ∀ i, Comparison g (chart i) (chart i).source Λ

/-- (C1)–(C3). Multiplicity counts the full chart domains. The
smaller balls are used only in the covering condition. -/
structure ControlledAtlas [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    (hg : IsRiemannian I g) (n : ℕ) (R₀ Λ : ℝ)
    (ι : Type*) [Countable ι] (N₀ : ℕ) (bounds : ℕ → ℝ)
    extends ControlledEnds hg n R₀ Λ where
  nonneg : ∀ m, 0 ≤ bounds m
  ballChart : ι → OpenPartialHomeomorph M X
  ballAtlas : ∀ a, ballChart a ∈ maximalAtlas I ∞ M
  ballTarget : ∀ a, (ballChart a).target = ball 0 2
  cover : ∀ p : M, ∃ a, p ∈ (ballChart a).source ∧ ballChart a p ∈ ball 0 1
  overlap : ∀ p : M, {a | p ∈ (ballChart a).source}.encard ≤ N₀
  ballComparison : ∀ a, Comparison g (ballChart a) (ballChart a).source Λ
  derivative : ∀ a, ∀ y ∈ ball (0 : X) 2, ∀ m, ∀ β : Sobolev.MultiIndex 3,
    (∑ j, β j) ≤ m → ∀ i j, |Sobolev.directional (Sobolev.coordinateDirections β)
      (fun z => metricMatrix (ballChart a) g z i j) y| ≤ bounds m

namespace ControlledEnds

variable [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {hg : IsRiemannian I g} {n : ℕ} {R₀ Λ : ℝ} (A : ControlledEnds hg n R₀ Λ)

theorem mem_target (i : Fin n) {x : X} : x ∈ (A.chart i).target ↔ R₀ < ‖x‖ := by
  rw [A.target]
  rfl

theorem bound (i : Fin n) {x : X} (hx : R₀ < ‖x‖) (v : X) :
    Λ⁻¹ * ‖v‖ ^ 2 ≤ Atlas.coefficients (A.chart i) g x v v ∧
    Atlas.coefficients (A.chart i) g x v v ≤ Λ * ‖v‖ ^ 2 :=
  (A.comparison i).bound x (by rw [(A.chart i).image_source_eq_target]; exact (A.mem_target i).mpr hx) v

theorem compact_of_empty (B : ControlledEnds hg 0 R₀ Λ) : IsCompact (univ : Set M) := by
  simpa [endCore] using B.compact (2*R₀) le_rfl

end ControlledEnds
end Curvature.Hilbert
