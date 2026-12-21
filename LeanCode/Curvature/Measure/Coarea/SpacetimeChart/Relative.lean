import Curvature.Measure.Coarea.NullSetting.Basic
import Curvature.Measure.Coarea.FoliationChart.Linear

/-!
# The allowed side of an adapted chart

For st:coarea:spacetime-chart, take a small ball in the image of the
ordinary ambient inverse. The part over interior times is convex. In
that part, membership of the inverse point in the original model is
both open and closed. Density gives the included caps as well.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Time.Domain} {x : E} {C W : Set E} {L : E →L[ℝ] ℝ}

theorem unique_time_side (J : Time.Domain) (L : E →L[ℝ] ℝ)
    (hs : Function.Surjective L) (ho : IsOpen W) :
    UniqueDiffOn ℝ (W ∩ L ⁻¹' J.carrier) := by
  rw [inter_comm]
  apply UniqueDiffOn.inter _ ho
  have hc : Convex ℝ J.carrier := convex_iff_ordConnected.mpr J.connected
  apply uniqueDiffOn_convex (hc.linear_preimage L.toLinearMap)
  obtain ⟨r,hr⟩ := J.interior_nonempty
  obtain ⟨v,rfl⟩ := hs r
  exact ⟨v,interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage L.continuous) hr⟩

theorem relative_image (J : Time.Domain) (L : E →L[ℝ] ℝ)
    (hL : IsOpenMap L) (hc : IsClosed C) (hx : x ∈ closure (interior C))
    (e : OpenPartialHomeomorph E E) (he : x ∈ e.source)
    (ho : IsOpen W) (hw : Convex ℝ W) (hp : e x ∈ W) (ht : W ⊆ e.target)
    (h : ∀ z ∈ e.source, z ∈ C →
      L (e z) ∈ J.carrier ∧ (L (e z) ∈ interior J.carrier ↔ z ∈ interior C)) :
    W ∩ e.symm ⁻¹' C = W ∩ L ⁻¹' J.carrier := by
  have hJ : Convex ℝ J.carrier := convex_iff_ordConnected.mpr J.connected
  let S := W ∩ L ⁻¹' interior J.carrier
  have hs : IsPreconnected S :=
    (hw.inter (hJ.interior.linear_preimage L.toLinearMap)).isPreconnected
  let A := e.target ∩ e.symm ⁻¹' interior C
  let B := e.target ∩ e.symm ⁻¹' Cᶜ
  have ha : IsOpen A := e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_interior
  have hb : IsOpen B := e.continuousOn_symm.isOpen_inter_preimage e.open_target hc.isOpen_compl
  have hd : Disjoint A B := disjoint_left.mpr fun _ hy hz => hz.2 (interior_subset hy.2)
  have heq (y : E) (hy : y ∈ W) (hz : e.symm y ∈ C) :
      L y ∈ J.carrier ∧ (L y ∈ interior J.carrier ↔ e.symm y ∈ interior C) := by
    have H := h _ (e.map_target (ht hy)) hz
    rwa [e.right_inv (ht hy)] at H
  have hcov : S ⊆ A ∪ B := by
    intro y hy
    by_cases hz : e.symm y ∈ C
    · exact Or.inl ⟨ht hy.1,(heq y hy.1 hz).2.mp hy.2⟩
    · exact Or.inr ⟨ht hy.1,hz⟩
  have hsa : (S ∩ A).Nonempty := by
    obtain ⟨w,⟨he',hw'⟩,hc'⟩ := mem_closure_iff_nhds.mp hx _
      (inter_mem (e.open_source.mem_nhds he)
        ((e.continuousAt he).preimage_mem_nhds (ho.mem_nhds hp)))
    exact ⟨e w, ⟨hw',(h w he' (interior_subset hc')).2.mpr hc'⟩,
      e.map_source he', by rw [mem_preimage,e.left_inv he']; exact hc'⟩
  have hall := hs.subset_left_of_subset_union ha hb hd hcov hsa
  refine Set.Subset.antisymm (fun y hy => ⟨hy.1,(heq y hy.1 hy.2).1⟩) ?_
  intro y hy
  have hcl : y ∈ closure (L ⁻¹' interior J.carrier) := by
    rw [← hL.preimage_closure_eq_closure_preimage L.continuous,
      hJ.closure_interior_eq_closure_of_nonempty_interior J.interior_nonempty]
    exact subset_closure hy.2
  have hcy : y ∈ closure S := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨v,⟨hv,hw'⟩,ht'⟩ := mem_closure_iff_nhds.mp hcl _ (inter_mem hU (ho.mem_nhds hy.1))
    exact ⟨v,hv,hw',ht'⟩
  have hm : MapsTo e.symm S C := fun _ hz => interior_subset (hall hz).2
  exact ⟨hy.1, hc.closure_eq.subset ((e.continuousAt_symm (ht hy.1)).continuousWithinAt.mem_closure
    hcy hm)⟩

end Curvature.Coarea
