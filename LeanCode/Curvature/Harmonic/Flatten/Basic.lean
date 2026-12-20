import Curvature.Harmonic.Chart
import Curvature.Geometry.RicciCoordinates.Metric

/-!
# Flat coordinate charts on a Euclidean open set

Lemma 17.47 (`st:fd019-2:chart-lengths`). The source is allowed to be a
proper neighbourhood of the centre. The target is a whole Euclidean ball.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.Flatten

open RicciCoordinates (Mat field)

structure IsFlatChart (G : X → Mat 3) (U : Set X) (z : X) (r : ℝ)
    (φ : OpenPartialHomeomorph X X) : Prop where
  positive : 0 < r
  source : φ.source ⊆ U
  center : z ∈ φ.source
  centered : φ z = 0
  target : φ.target = ball 0 r
  smooth : ContDiffOn ℝ ∞ φ φ.source
  inverse : ContDiffOn ℝ ∞ φ.symm φ.target
  pullback : ∀ x ∈ φ.source, ∀ v w : X,
    ⟪fderiv ℝ φ x v,fderiv ℝ φ x w⟫ = field G x v w

end Curvature.Harmonic.Flatten
