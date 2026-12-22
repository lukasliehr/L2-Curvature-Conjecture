import Curvature.Calculus.LapseEnergy.Tests
import Curvature.Green.Inverse
import Curvature.Green.Truncation.SmallSet

/-!
# Cutoffs and constants for the local Poisson bound

For `st:fd094-1:green-lapse`, both cutoff derivatives have a
common bound. The second cutoff equals one on the transition of
the first one. No derivative of the metric enters the constants.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M}

structure Cutoffs (hg : IsRiemannian I g) (D : Set M) (r K : ℝ) (χ θ : tests M) : Prop where
  supportχ : tsupport χ.val ⊆ D
  supportθ : tsupport θ.val ⊆ D
  rangeχ : ∀ x, χ.val x ∈ Icc (0:ℝ) 1
  boundχ : ∀ x, hg.differentialNorm χ.val x ≤ K/r
  boundθ : ∀ x, hg.differentialNorm θ.val x ≤ K/r
  transition : ∀ x, hg.differentialNorm χ.val x ≠ 0 → θ.val x = 1

def firstCost (S V : ℝ) := 3/2 * S^2 * V^(2/3:ℝ)
def squareCost (S V : ℝ) := 3 * S^4 * V^(1/3:ℝ)

def cost (S V K : ℝ) := 1 + firstCost S V + 4*K^2*squareCost S V

theorem cost_pos {S V K : ℝ} (_hS : 0 ≤ S) (hV : 0 ≤ V) (_hK : 0 ≤ K) :
    0 < cost S V K := by
  unfold cost firstCost squareCost
  positivity

end Curvature.Exterior.GreenLapse
