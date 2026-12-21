import Curvature.Geometry.Time.Ends
import Curvature.Analysis.TimeDerivative

/-!
# Within-derivatives on a time domain

The interval subtype in `st:zp-s208:intervals` has a nondegenerate
carrier, giving uniqueness even at both attained ends. There the
within-filter is the corresponding one-sided filter on the real line.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Time.Domain

variable (J : Domain)

theorem uniqueDiff : UniqueDiffOn ℝ J.carrier :=
  Time.uniqueDiff J.connected J.nontrivial

theorem subset_closure_interior : J.carrier ⊆ closure (interior J.carrier) := by
  rw [(J.connected.convex (𝕜 := ℝ)).closure_interior_eq_closure_of_nonempty_interior
    J.interior_nonempty]
  exact subset_closure

theorem nhdsWithin_lower {s : J} (hs : s ∈ J.lowerEnd) :
    𝓝[J.carrier] s.val = 𝓝[≥] s.val := by
  have ha := (J.mem_lowerEnd_iff s).mp hs
  obtain ⟨b,hb⟩ := (J.not_upperEnd_iff s).mp (disjoint_left.mp J.ends_disjoint hs)
  refine le_antisymm (nhdsWithin_mono _ ha.2) (nhdsWithin_le_of_mem ?_)
  exact mem_of_superset (Ico_mem_nhdsGE (show s.val < b.val from hb))
    (Ico_subset_Icc_self.trans (J.connected.out s.property b.property))

theorem nhdsWithin_upper {s : J} (hs : s ∈ J.upperEnd) :
    𝓝[J.carrier] s.val = 𝓝[≤] s.val := by
  have hb := (J.mem_upperEnd_iff s).mp hs
  obtain ⟨a,ha⟩ := (J.not_lowerEnd_iff s).mp (disjoint_left.mp J.ends_disjoint.symm hs)
  refine le_antisymm (nhdsWithin_mono _ hb.2) (nhdsWithin_le_of_mem ?_)
  exact mem_of_superset (Ioc_mem_nhdsLE (show a.val < s.val from ha))
    (Ioc_subset_Icc_self.trans (J.connected.out a.property s.property))

end Curvature.Time.Domain
