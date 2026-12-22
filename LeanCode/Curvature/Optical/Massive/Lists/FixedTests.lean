import Curvature.Optical.Massive.Lists.Subspace

/-!
# Compact test closure in the parallel subbundle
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

def FixedTest (f : Tests p q) := ∀ x, pack f x ∈ R.fibre x

theorem project_fixed (f : Tests p q) : R.FixedTest (R.projectTest f) :=
  fun x => R.mem.mpr (R.idem x (pack f x))

theorem fixed_lift {f : Tests p q} (hf : R.FixedTest f) : lift L f ∈ R.Domain := by
  exact (R.domain_iff _).mpr ((R.pivot_iff (inclusion L p q (lift L f))).mpr
    ((Graph.inclusion_lift L f).mono fun x he => he.symm ▸ hf x))

theorem graph_closure :
    (R.Domain : Set (FullGraph L p q)) = closure (lift L '' {f | R.FixedTest f}) :=
  Sums.projection_closure (lift L) R.projectTest R.FixedTest R.onGraph
    R.onGraph.continuous R.domain_closed (fun u => (R.mem_domain u).mp)
    R.onGraph_lift R.project_fixed (fun _ => R.fixed_lift) (Graph.approximate L)


end Curvature.Optical.Massive.Projection
