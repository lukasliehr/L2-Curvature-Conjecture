import Curvature.WaveAtlas.Atlas.Translate

/-!
# Controlled atlases of maximal vacuum initial data

Definition `st:wave-atlas:atlas`. A fixed layout has the prescribed
inner cover. Its control uses the actual metric of the labelled
datum. Mixed and weighted bounds are separate predicates on these
same charts and both of the original tensors.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

structure Atlas (D : MaximalData) (r R : ℝ) (N : ℕ) (Λ : ℝ) where
  layout : Layout D.M r R N
  controlled : layout.Controlled D.g Λ

namespace Atlas

variable {D : MaximalData} {r R Λ : ℝ} {N : ℕ} (L : Atlas D r R N Λ)

abbrev MixedBound (M : ℝ) := L.layout.MixedBound D.g D.k M
abbrev WeightedBound (M : ℝ) := L.layout.WeightedBound D.g D.k M

end Atlas
end Curvature.WaveAtlas
