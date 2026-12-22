import Curvature.Optical.Massive.Lists.ProjectionLemmas
import Curvature.Optical.Massive.Lists.Contract

/-!
# The closed graph of a parallel subbundle

The fixed graph is exactly the closure of the compact smooth tests
taking values in the subbundle. In particular no condition beyond
componentwise H¹ membership is needed for a section already fixed
in the pivot.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Projection

open Sharp (X)
open Sharp.Frame (Leaf)
open scoped Sharp.Frame.Leaf
open Graph (lift pack inclusion)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] {K : ℝ} {p q : ι → ℕ} {L : Leaf K} (R : Projection L p q)

def onGraph : FullGraph L p q →L[ℝ] FullGraph L p q := R.graph_extension.choose

theorem onGraph_value (u : FullGraph L p q) :
    inclusion L p q (R.onGraph u) = R.onPivot (inclusion L p q u) :=
  R.graph_extension.choose_spec.1 u

theorem onGraph_bound (u : FullGraph L p q) : ‖R.onGraph u‖ ≤ ‖u‖ :=
  R.graph_extension.choose_spec.2 u

theorem onGraph_lift (f : Tests p q) : R.onGraph (lift L f) = lift L (R.projectTest f) :=
  Graph.injective L p q ((R.onGraph_value _).trans (R.project_lift f).symm)


end Curvature.Optical.Massive.Projection
