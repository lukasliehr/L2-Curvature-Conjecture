import Curvature.Optical.Massive.Lists.Subspace

/-!
# Projection to the fixed graph and the restricted value map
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

def restrictGraph : FullGraph L p q →L[ℝ] R.Domain :=
  Sums.proj (H := fun k => L.Space (p k + q k)) R.onGraph R.onGraph_idem

theorem restrictGraph_bound (u : FullGraph L p q) : ‖R.restrictGraph u‖ ≤ ‖u‖ :=
  R.onGraph_bound u

theorem restrictGraph_subtype (u : R.Domain) : R.restrictGraph u.val = u :=
  Sums.proj_id (H := fun k => L.Space (p k + q k)) R.onGraph R.onGraph_idem u

def iota : R.Domain →L[ℝ] R.Pivot :=
  Sums.incl (H := fun k => L.Space (p k + q k)) R.onGraph (inclusion L p q) R.Pivot R.domain_iff

theorem iota_val (u : R.Domain) : (R.iota u).val = inclusion L p q u.val := rfl

theorem iota_injective : Function.Injective R.iota :=
  Sums.incl_injective (H := fun k => L.Space (p k + q k)) R.onGraph (inclusion L p q) R.Pivot R.domain_iff (Graph.injective L p q)

theorem iota_restrict (u : FullGraph L p q) :
    R.iota (R.restrictGraph u) = R.restrictPivot (inclusion L p q u) :=
  Subtype.ext (R.onGraph_value u)


end Curvature.Optical.Massive.Projection
