import Curvature.Initial.OverlapCoefficients.Basic

/-!
# Joint coefficient bounds at one chart centre

All fixed-coordinate errors have a small factor, even in order zero.
A single slot with vanishing slope component annihilates the flat jet.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Parabolic.Graph (Field Plane)
open SpatialRemainders (Source)
open Local.Rotation (Index)
open Sobolev (directional axis)

abbrev Letter := SpatialRemainders.Index ⊕ Fin 2

def letter : Letter → Domain
  | .inl j => (SpatialRemainders.direction j,0)
  | .inr j => (0,axis j)

def leadingError (g : Field) (i : Index) (z : Domain) := chartA g i z - A₀ z.1.2.2
def lowerError (g k : Field) (i : Index) (z : Domain) := chartF g k i z - F₀ z.1.2.2

def length (g k : Field) (i : Index) (j : ℕ) (z : Domain) :=
  √(∑ a : Fin j → Letter,
    (‖directional ((List.ofFn a).map letter) (leadingError g i) z‖ +
      |directional ((List.ofFn a).map letter) (lowerError g k i) z|)^2)

structure Chart (g k : Field) (i : Index) (z : Domain) (m : ℕ) (L η : ℝ) : Prop where
  smooth_A : ContDiffAt ℝ ∞ (chartA g i) z
  smooth_F : ContDiffAt ℝ ∞ (chartF g k i) z
  elliptic : Parabolic.Interior.Elliptic (chartA g i z)
  error : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (leadingError g i) z‖ +
    ‖iteratedFDeriv ℝ j (lowerError g k i) z‖ ≤ L * η
  ordered : ∀ j ≤ m, length g k i j z ≤ L * η
  matrix : ∀ j k (l : List Domain), l.length ≤ m → (∀ v ∈ l, ‖v‖ ≤ 1) →
    |directional l (fun y => chartA g i y j k) z| ≤ L
  source : ∀ l : List Domain, l.length ≤ m → (∀ v ∈ l, ‖v‖ ≤ 1) →
    |directional l (chartF g k i) z| ≤ L
  matrix_explicit : ∀ j k (l : List Domain), l.length ≤ m → (∀ v ∈ l, ‖v‖ ≤ 1) →
    (∃ v ∈ l, v.1.2.2 = 0) → |directional l (fun y => chartA g i y j k) z| ≤ L * η
  source_explicit : ∀ l : List Domain, l.length ≤ m → (∀ v ∈ l, ‖v‖ ≤ 1) →
    (∃ v ∈ l, v.1.2.2 = 0) → |directional l (chartF g k i) z| ≤ L * η

end Curvature.Initial.OverlapCoefficients
