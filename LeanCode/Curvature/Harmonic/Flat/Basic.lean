import Curvature.Harmonic.Chart
import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Metric hypotheses for Euclidean development

For `sc:harmonic:flat-development` all radii and distances use the
given metrics. Maps are total functions with conditions on the indicated
sets. No length structure or smooth atlas is assumed.
-/

open Filter Metric Set
open scoped Topology
noncomputable section

namespace Curvature.Harmonic.Flat

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- Preservation of all pairwise distances on the indicated set. -/
def DistOn (f : Y → Z) (s : Set Y) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y

/-- Each point has a Euclidean chart onto a ball of the same radius. -/
def Charts (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ y : Y, ∃ r : ℝ, 0 < r ∧ ∃ f : Y → X,
    f y = 0 ∧ DistOn f (ball y r) ∧ SurjOn f (ball y r) (ball 0 r)

/-- Local distance preservation on an open set. -/
def Local (f : X → Y) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ s ∧ DistOn f (ball x r)

/-- Finite chains with arbitrary mesh and strict upper length budget. -/
def Chains (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ x : Y, ∀ R : ℝ, 0 < R → ∀ y ∈ ball x R, ∀ h : ℝ, 0 < h →
    ∃ (n : ℕ) (z : ℕ → Y), z 0 = x ∧ z n = y ∧
      (∀ i < n, dist (z i) (z (i+1)) < h) ∧ ∑ i ∈ Finset.range n, dist (z i) (z (i+1)) < R

/-- One separation distance and one cubic lower bound for all levels. -/
def Growth (p : Y) : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∃ s : Finset Y,
    (s : Set Y) ⊆ ball p ((n : ℝ) + 1) ∧ c * (n : ℝ)^3 ≤ (s.card : ℝ) ∧
    (s : Set Y).Pairwise fun x y => δ ≤ dist x y

end Curvature.Harmonic.Flat
