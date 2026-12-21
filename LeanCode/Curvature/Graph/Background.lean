import Curvature.Graph.Background.Integration
import Curvature.Graph.WeakCoordinates

/-!
# Graph background

In item (6) of `st:graph-b:background` the first slot of each
ordered Hessian is the differentiating direction. Item (9) uses
`Graph.segment_taylor`. For (29), `Graph.inclusion_chart` preserves
the unit real time tangent even where a cut creates a new face.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph.Background

theorem weak_label {P : OpenPartialHomeomorph X X} {f : X → ℝ} {H : X → X →L[ℝ] X →L[ℝ] ℝ}
    (h : WeakTwo (tgt P) 4 f (fderiv ℝ f) H) (hP : ContDiffOn ℝ ∞ P P.source)
    (hi : ContDiffOn ℝ ∞ P.symm P.target) :
    WeakTwo (src P) 4 (f ∘ P) (compFirst P (fderiv ℝ f)) (compSecond P (fderiv ℝ f) H) :=
  h.comp (by norm_num) hP (hi.of_le (by simp))

end Curvature.Graph.Background
