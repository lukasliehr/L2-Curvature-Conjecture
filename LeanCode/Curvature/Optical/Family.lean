import Curvature.Optical.Flow.Solution
import Curvature.Parabolic.Path.Spatial

/-!
# Families of trajectories with differentiable initial data

The conclusions of Lemma 29.13 (`st:fd031-1:initial-derivatives`) use
the same trajectories on the whole compact interval. The parameter
derivatives and their time derivatives take values in the spaces of
continuous multilinear maps with the operator norm.
-/

open Set Curvature.Parabolic
open scoped ContDiff

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

structure InitialFamily (k : ℕ∞) (U : Set (ℝ × E)) (V : ℝ × E → E) (t₀ : Icc a b)
    (W : Set E) (z : ℝ × E → E) : Prop where
  solution : ∀ x ∈ W, Solution U V (Icc a b) (fun t => z (t, x))
  initial : ∀ x ∈ W, z (t₀, x) = x
  paths : ∃ Z : E → C(Icc a b, E), ContDiffOn ℝ k Z W ∧
    ∀ x ∈ W, ∀ t : Icc a b, Z x t = z (t, x)
  spatial : SpatialRegular k (Icc a b ×ˢ W) z
  velocity : SpatialRegular k (Icc a b ×ˢ W) (fun p => V (p.1, z p))
  time_jet : ∀ j : ℕ, (j : ℕ∞) ≤ k → ∀ t ∈ Icc a b, ∀ x ∈ W,
    HasDerivWithinAt (fun s => spatialJet j z (s, x))
      (spatialJet j (fun p => V (p.1, z p)) (t, x)) (Icc a b) t
  time_spatial : ∀ t ∈ Icc a b, ∀ x ∈ W,
    HasDerivWithinAt (fun s => spatialDeriv z (s, x))
      ((spatialDeriv V (t, z (t, x))).comp (spatialDeriv z (t, x))) (Icc a b) t
  initial_spatial : ∀ x ∈ W, spatialDeriv z (t₀, x) = ContinuousLinearMap.id ℝ E
  joint : ∀ ℓ : ℕ∞, ContDiffOn ℝ ℓ V U →
    ContDiffOn ℝ (min k (ℓ + 1)) z (Ioo a b ×ˢ W)

end Curvature.Optical
