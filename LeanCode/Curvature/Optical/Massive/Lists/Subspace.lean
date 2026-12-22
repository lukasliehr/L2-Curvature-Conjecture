import Curvature.Optical.Massive.Lists.Fixed
import Curvature.Optical.Massive.Lists.Lifted

/-!
# Restriction of the graph inclusion to the fixed subspace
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

def Domain := Sums.fixed (H := fun i => L.Space (p i + q i)) R.onGraph

theorem mem_domain (u : FullGraph L p q) : u ∈ R.Domain ↔ R.onGraph u = u :=
  Sums.fixed_iff (H := fun i => L.Space (p i + q i)) R.onGraph u

theorem domain_iff (u : FullGraph L p q) :
    u ∈ R.Domain ↔ inclusion L p q u ∈ R.Pivot :=
  Sums.projection_iff (inclusion L p q) R.onPivot R.onGraph
    (Graph.injective L p q) R.onGraph_value u (R.mem_domain u) (R.mem_pivot _)

theorem onGraph_idem (u : FullGraph L p q) : R.onGraph (R.onGraph u) = R.onGraph u :=
  Sums.projection_idem (inclusion L p q) R.onPivot R.onGraph
    (Graph.injective L p q) R.onPivot_idem R.onGraph_value u

theorem domain_closed : IsClosed (R.Domain : Set (FullGraph L p q)) :=
  Sums.fixed_closed (H := fun i => L.Space (p i + q i)) R.onGraph

instance domain_complete : CompleteSpace R.Domain := R.domain_closed.completeSpace_coe

end Curvature.Optical.Massive.Projection
