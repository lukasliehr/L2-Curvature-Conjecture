import Curvature.WaveAtlas.Input
import Curvature.WaveAtlas.EndCaps

/-!
# The original label cover and closed subdomains

Part one of `st:fd203-3:cover`. An original core may occur more
than once. Its selected representative has the same source and
the same values there.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas.Layout

open Harmonic (X)
open Green (closedTail endCap)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H : ℝ} {N : ℕ} (L : Layout Y r R N)

theorem U_cover (x : Y) : ∃ i : L.Patches, x ∈ L.U i := by
  by_cases hx : x ∈ endCap L.Φ (R+3*r)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (L.cap_cover hx)
    obtain ⟨j,hj⟩ := L.represents i
    have hs : x ∈ (L.φ j.val).source := hj.source_eq.symm ▸ hi.1
    have he := mem_ball_zero_iff.mp (show L.φ i x ∈ ball (0:X) r from hi.2)
    refine ⟨some j,hs,?_⟩
    change ‖L.φ j.val x‖ < 5*r/4
    rw [hj.eqOn hs]
    linarith [L.r_mem.1]
  have hs : x ∈ Green.endTail L.Φ (R+3*r) := not_not.mp hx
  exact ⟨none,hs.1,lt_trans (by linarith [L.r_mem.1] : R+r < R+3*r) hs.2⟩

theorem original_cover : ⋃ i, L.U i = univ :=
  iUnion_eq_univ_iff.mpr L.U_cover

def smallClosed (i : Fin N) := (L.φ i).source ∩ L.φ i ⁻¹' closedBall (0:X) (5*r/4)

theorem small_compact (i : Fin N) : IsCompact (L.smallClosed i) :=
  compact_ball (by rw [L.core_target]; exact closedBall_subset_ball (by linarith [L.r_mem.1]))

theorem P_core (i : ↥L.representatives) : L.P (some i) = L.smallClosed i.val := by
  rw [P,Domains.F,ball_eq,closure_ball _ (by linarith [L.r_mem.1] : 5*r/4 ≠ 0)]
  rfl

theorem P_core_compact (i : ↥L.representatives) : IsCompact (L.P (some i)) := by
  rw [L.P_core]; exact L.small_compact _

theorem P_end : L.P none = closedTail L.Φ (R+r) := by
  rw [P,Domains.F,exterior_eq,closure_compl,interior_closedBall' _ _]
  ext x
  simp only [mem_inter_iff,mem_preimage,mem_compl_iff,mem_ball_zero_iff,not_lt]
  rfl

variable [T2Space Y] [NoncompactSpace Y]

theorem P_closed (i : L.Patches) : IsClosed (L.P i) := by
  cases i with
  | none => rw [L.P_end]; exact L.tail_closed (by linarith [L.r_mem.1])
  | some i => exact (L.P_core_compact i).isClosed

theorem radius_exists :
    ∃ H, R+5 ≤ H ∧ ∀ i, L.smallClosed i ⊆ endCap L.Φ H := by
  obtain ⟨a,_,ha⟩ := L.compact_inside (isCompact_iUnion L.small_compact)
  exact ⟨max (R+5) a,le_max_left ..,fun i =>
    (subset_iUnion L.smallClosed i).trans (ha.trans
      (interior_subset.trans (L.cap_mono (le_max_right ..))))⟩

end Curvature.WaveAtlas.Layout
