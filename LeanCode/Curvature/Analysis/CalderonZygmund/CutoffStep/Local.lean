import Curvature.Analysis.CalderonZygmund.Localization.Spaces
import Curvature.Weighted.Locality

/-!
# Agreement of the two local L² Sobolev conventions

Testing every weak derivative on compact subsets gives exactly the
same class as requiring Sobolev membership on every relatively
compact open subset.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Elliptic.CZ

open Weighted (Region vol LocalSobolev)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {O : Region} {u : X → E} {k : ℕ}

theorem MemWkp.localSobolev (hu : MemWkp O k 2 u) : LocalSobolev O k u := by
  refine ⟨fun _ hK _ => hu.memLp.mono_measure (Measure.restrict_mono_set _ hK),fun α => ?_⟩
  obtain ⟨w,hw,hm⟩ := hu α.val (Weighted.mem_indices.mp α.property)
  exact ⟨w,fun _ hK _ => hm.mono_measure (Measure.restrict_mono_set _ hK),hw⟩

theorem local_iff : MemWloc O k 2 u ↔ LocalSobolev O k u := by
  constructor
  · intro hu
    apply Weighted.LocalSobolev.of_local
    intro x hx
    obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (O.isOpen.mem_nhds hx)
    let V : Region := ⟨ball x r,isOpen_ball⟩
    have hc : closure (V : Set X) ⊆ closedBall x r := closure_ball_subset_closedBall
    exact ⟨V,mem_ball_self hr,ball_subset_closedBall.trans hB,
      (hu V ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure hc)
        (hc.trans hB)).localSobolev⟩
  · intro hu V hc hV α hα
    exact ⟨_,Sobolev.HasWeakDeriv.restrict (hu.partial (α := α) hα) (subset_closure.trans hV),
      (hu.partial_local (α := α) hα _ hV hc).mono_measure (Measure.restrict_mono_set _ subset_closure)⟩

end Curvature.Elliptic.CZ
